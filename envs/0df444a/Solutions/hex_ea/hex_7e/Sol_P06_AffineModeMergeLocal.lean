-- Prove2me | solution 1 for P06_AffineModeMergeLocal
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T23:13:50.50219+00:00
-- url     : https://prove2.me/submissions/d1fd2016-1dfb-4e6b-9468-dc5ff49c3c55

import Definitions.hex_ac.hex_47.Def_P06_AffineModeMergeModel
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel
import Mathlib.LinearAlgebra.Span.Basic

namespace AffineModeMerge

/-- Disjoint regions inside a container fill it exactly when their cardinalities
sum to the container's cardinality. -/
theorem exact_cover_of_cardinality {α : Type} [Fintype α] [DecidableEq α]
    {k : ℕ} (regions : Fin k → Finset α) (container : Finset α)
    (hsub : ∀ i, regions i ⊆ container)
    (hdisj : ∀ i j, i ≠ j → Disjoint (regions i) (regions j))
    (hcard : (∑ i, (regions i).card) = container.card) :
    (Finset.univ.biUnion regions) = container := by
  have hp : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint regions := by
    intro i hi j hj hij
    exact hdisj i j hij
  have hsubset : Finset.univ.biUnion regions ⊆ container := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨i, hi, hxi⟩
    exact hsub i hxi
  apply Finset.eq_of_subset_of_card_le hsubset
  rw [Finset.card_biUnion hp]
  simpa using hcard.symm.le

/-- For pairwise-disjoint subsets of a container, exact union is equivalent
to equality of the total cardinalities. -/
theorem exact_cover_iff_cardinality {α : Type} [Fintype α] [DecidableEq α]
    {k : ℕ} (regions : Fin k → Finset α) (container : Finset α)
    (hsub : ∀ i, regions i ⊆ container)
    (hdisj : ∀ i j, i ≠ j → Disjoint (regions i) (regions j)) :
    Finset.univ.biUnion regions = container ↔
      (∑ i, (regions i).card) = container.card := by
  have hp : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint regions := by
    intro i hi j hj hij
    exact hdisj i j hij
  constructor
  · intro h
    calc
      (∑ i, (regions i).card) = (Finset.univ.biUnion regions).card := by
        rw [Finset.card_biUnion hp]
      _ = container.card := congrArg Finset.card h
  · intro hcard
    exact exact_cover_of_cardinality regions container hsub hdisj hcard

/-- Given the ordinary specialization and zero-slot identity for every lift,
the sum retains both identities, and specializes to the sum of the weights times q. -/
theorem summed_weighted_lifts {ι R : Type} [Fintype ι] [Semiring R]
    (specialize zeroSlot : R →+ R) (weights lifts : ι → R) (q : R)
    (hs : ∀ i, specialize (lifts i) = weights i * q)
    (hz : ∀ i, zeroSlot (lifts i) = 0) :
    specialize (∑ i, lifts i) = (∑ i, weights i) * q ∧
      zeroSlot (∑ i, lifts i) = 0 := by
  constructor
  · rw [map_sum]
    simp_rw [hs]
    exact (Finset.sum_mul (Finset.univ : Finset ι) weights q).symm
  · rw [map_sum]
    exact Finset.sum_eq_zero fun i _ => hz i

/-- The union of two nonempty cosets of the same direction is the affine coset
with direction enlarged by their displacement. -/
theorem same_direction_cosets :
    ∀ {E : Type} [AddCommGroup E] [Module (ZMod 2) E]
      (a b : E) (V : Submodule (ZMod 2) E),
      affineCoset a V ∪ affineCoset b V =
        affineCoset a (V ⊔ Submodule.span (ZMod 2) ({b - a} : Set E)) := by
  intro E _ _ a b V
  ext x
  change (x - a ∈ V ∨ x - b ∈ V) ↔
    x - a ∈ V ⊔ Submodule.span (ZMod 2) ({b - a} : Set E)
  constructor
  · rintro (h | h)
    · rw [Submodule.mem_sup]
      exact ⟨x - a, h, 0, Submodule.zero_mem _, by simp⟩
    · rw [Submodule.mem_sup]
      refine ⟨x - b, h, b - a, Submodule.mem_span_singleton_self _, ?_⟩
      abel
  · intro h
    rw [Submodule.mem_sup] at h
    rcases h with ⟨u, hu, v, hv, hx⟩
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.mp hv
    have ht : t = 0 ∨ t = 1 := by
      fin_cases t <;> first | exact Or.inl rfl | exact Or.inr rfl
    rcases ht with ht | ht
    · subst t
      left
      have hx' : x - a = u := by simpa using hx.symm
      rw [hx']
      exact hu
    · subst t
      right
      have hx' : x - a = u + (b - a) := by simpa using hx.symm
      have hxb : x - b = u := by
        calc
          x - b = (x - a) - (b - a) := by abel
          _ = (u + (b - a)) - (b - a) := by rw [hx']
          _ = u := by abel
      rw [hxb]
      exact hu

/-- An F₂ affine coset is nonempty and closed under x+y+z. -/
theorem affineCoset_is_affine :
    ∀ {E : Type} [AddCommGroup E] [Module (ZMod 2) E]
      (a : E) (V : Submodule (ZMod 2) E), AffineSet (affineCoset a V) := by
  intro E _ _ a V
  constructor
  · refine ⟨a, ?_⟩
    change a - a ∈ V
    simp
  · intro x hx y hy z hz
    change x - a ∈ V at hx
    change y - a ∈ V at hy
    change z - a ∈ V at hz
    change x + y + z - a ∈ V
    have heq : x + y + z - a = (x - a) + (y - a) + (z - a) := by
      simp only [ZModModule.sub_eq_add]
      have htwo : a + a = 0 := ZModModule.add_self a
      symm
      calc
        (x + a) + (y + a) + (z + a) = x + y + z + ((a + a) + a) := by ac_rfl
        _ = x + y + z + a := by rw [htwo, zero_add]
    rw [heq]
    exact V.add_mem (V.add_mem hx hy) hz

/-- The union of same-direction cosets is affine, as an immediate consequence
of the exact enlarged-coset identity. -/
theorem same_direction_union_affine :
    ∀ {E : Type} [AddCommGroup E] [Module (ZMod 2) E]
      (a b : E) (V : Submodule (ZMod 2) E),
      AffineSet (affineCoset a V ∪ affineCoset b V) := by
  intro E _ _ a b V
  rw [same_direction_cosets]
  exact affineCoset_is_affine a _

/-- In F₂³, the four stated lines are a pairwise-disjoint partition. -/
theorem four_lines_partition :
    Disjoint L₁ L₂ ∧ Disjoint L₁ L₃ ∧ Disjoint L₁ L₄ ∧
    Disjoint L₂ L₃ ∧ Disjoint L₂ L₄ ∧ Disjoint L₃ L₄ ∧
    L₁ ∪ L₂ ∪ L₃ ∪ L₄ = Finset.univ := by
  classical
  decide

/-- The four two-point regions also satisfy the exact cardinality criterion. -/
theorem four_lines_exact_cover :
    Finset.univ.biUnion fourLines = (Finset.univ : Finset Point) := by
  apply exact_cover_of_cardinality fourLines Finset.univ
  · intro i
    exact Finset.subset_univ _
  · intro i j hij
    revert hij
    fin_cases i <;> fin_cases j <;> decide
  · decide

/-- Each pair of the four lines has a non-affine union, so no pair can be merged
as a single affine region. -/
theorem no_pair_affine :
    ¬ Affine (L₁ ∪ L₂) ∧ ¬ Affine (L₁ ∪ L₃) ∧ ¬ Affine (L₁ ∪ L₄) ∧
    ¬ Affine (L₂ ∪ L₃) ∧ ¬ Affine (L₂ ∪ L₄) ∧ ¬ Affine (L₃ ∪ L₄) := by
  have bad (s : Finset Point) (x y z : Point)
      (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s)
      (hout : x + y + z ∉ s) : ¬ Affine s := by
    rintro ⟨_, hclosed⟩
    exact hout (hclosed x hx y hy z hz)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact bad _ p000 p001 p010 (by decide) (by decide) (by decide) (by decide)
  · exact bad _ p000 p001 p011 (by decide) (by decide) (by decide) (by decide)
  · exact bad _ p000 p001 p101 (by decide) (by decide) (by decide) (by decide)
  · exact bad _ p010 p100 p011 (by decide) (by decide) (by decide) (by decide)
  · exact bad _ p010 p100 p101 (by decide) (by decide) (by decide) (by decide)
  · exact bad _ p011 p110 p101 (by decide) (by decide) (by decide) (by decide)

/-- Their four translation directions are all different. -/
theorem distinct_directions :
    p000 + p001 ≠ p010 + p100 ∧ p000 + p001 ≠ p011 + p110 ∧
    p000 + p001 ≠ p101 + p111 ∧ p010 + p100 ≠ p011 + p110 ∧
    p010 + p100 ≠ p101 + p111 ∧ p011 + p110 ≠ p101 + p111 := by
  decide
/-- The package theorem combines both directions of the finite count criterion,
ordinary lift addition, F₂ coset coalescence, and the concrete separation case. -/
theorem P06_AffineModeMergeLocal : Statement := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro α _ _ k regions container hsub hdisj
    exact exact_cover_iff_cardinality regions container hsub hdisj
  · intro ι R _ _ specialize zeroSlot weights lifts q hs hz
    exact summed_weighted_lifts specialize zeroSlot weights lifts q hs hz
  · intro E _ _ a b V
    exact ⟨same_direction_cosets a b V, same_direction_union_affine a b V⟩
  · exact ⟨four_lines_exact_cover, no_pair_affine, distinct_directions⟩

end AffineModeMerge

theorem solution : AffineModeMerge.Statement :=
  AffineModeMerge.P06_AffineModeMergeLocal
