import Mathlib.GroupTheory.Complement
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.SetLike.Fintype
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Data.Nat.GCD.Basic

/-- Subsets of G that are both left and right transversals of A. -/
def ALMCoprime.TwoSidedTransversals {G : Type} [Group G] (A : Subgroup G) : Type :=
  {T : Set G // Subgroup.IsComplement T (A : Set G) ∧
    Subgroup.IsComplement (A : Set G) T}

/-- The probability that a uniformly chosen left transversal of A is also a right transversal. -/
noncomputable def ALMCoprime.probability {G : Type} [Group G] [Finite G]
    (A : Subgroup G) : ℚ :=
  (Nat.card (ALMCoprime.TwoSidedTransversals A) : ℚ) / (Nat.card A : ℚ) ^ A.index

/-- The minimum probability over all subgroups of the finite group G. -/
noncomputable def ALMCoprime.tp (G : Type) [Group G] [Finite G] : ℚ := by
  classical
  letI := Fintype.ofFinite (Subgroup G)
  exact (Finset.univ : Finset (Subgroup G)).inf' Finset.univ_nonempty
    (ALMCoprime.probability : Subgroup G → ℚ)

/-- The coprime-order assertion in Aivazidis–Loukaki–Müller Problem 5.3. -/
def wishpool_target_prop : Prop :=
  ∀ (G K : Type) (_ : Group G) (_ : Group K) (_ : Finite G) (_ : Finite K),
    (Nat.card G).Coprime (Nat.card K) →
      ALMCoprime.tp (G × K) =
        min (ALMCoprime.tp G ^ Nat.card K) (ALMCoprime.tp K ^ Nat.card G)
