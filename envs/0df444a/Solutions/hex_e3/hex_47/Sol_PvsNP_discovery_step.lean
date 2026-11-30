-- Prove2me | solution 1 for PvsNP.discovery_step
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-28T10:31:04.131733+00:00
-- url     : https://prove2.me/submissions/b918d7b1-349a-49a7-af80-ba2d46b7f5f9

import Mathlib

set_option autoImplicit false

namespace OrderedSelectorProof

variable {I Row : Type} [DecidableEq I]

/-- A high context is represented by the set of coordinates set to one. -/
def ordinal (weight : I → ℕ) (context : Finset I) : ℕ :=
  ∑ i ∈ context, weight i

/-- A pair differing only at one coordinate witnesses essentiality. -/
def Essential (row : Finset I → Row) (i : I) : Prop :=
  ∃ a b, (∀ j, j ≠ i → (j ∈ a ↔ j ∈ b)) ∧ row a ≠ row b

/-- Keeping only the known coordinates produces the smallest context
in the entire fibre, since context weights are nonnegative. -/
theorem key_seen_iff (weight : I → ℕ) (known current : Finset I) :
    (∃ earlier, ordinal weight earlier < ordinal weight current ∧
        earlier ∩ known = current ∩ known) ↔
      ordinal weight (current ∩ known) < ordinal weight current := by
  constructor
  · rintro ⟨earlier, before, same⟩
    have le : ordinal weight (earlier ∩ known) ≤ ordinal weight earlier :=
      Finset.sum_le_sum_of_subset Finset.inter_subset_left
    rw [same] at le
    exact le.trans_lt before
  · intro before
    refine ⟨current ∩ known, before, ?_⟩
    simp [Finset.inter_assoc]

/-- At the first inconsistency with a key, each previously unknown
one-coordinate is essential. Erasing it gives an earlier context
with the original key and hence the original predicted row. -/
theorem mismatch_adds_essential (weight : I → ℕ) (positive : ∀ i, 0 < weight i)
    (row : Finset I → Row) (known current : Finset I) (expected : Row)
    (agreesEarlier : ∀ a, ordinal weight a < ordinal weight current →
      a ∩ known = current ∩ known → row a = expected)
    (mismatch : row current ≠ expected) :
    ∀ i ∈ current \ known, Essential row i := by
  intro i new
  obtain ⟨set, missing⟩ := Finset.mem_sdiff.mp new
  have before : ordinal weight (current.erase i) < ordinal weight current := by
    unfold ordinal
    have split := Finset.sum_erase_add (s := current) weight set
    have gain := positive i
    omega
  have same : current.erase i ∩ known = current ∩ known := by
    ext j
    simp only [Finset.mem_inter, Finset.mem_erase]
    constructor
    · exact fun h => ⟨h.1.2, h.2⟩
    · rintro ⟨inside, old⟩
      refine ⟨⟨?_, inside⟩, old⟩
      rintro rfl
      exact missing old
  refine ⟨current, current.erase i, ?_, ?_⟩
  · intro j other
    simp [Finset.mem_erase, other]
  · rw [agreesEarlier _ before same]
    exact mismatch

/-- Once the currently set unknown bits have all been inserted, the
current context is itself the smallest member of its refined fibre. -/
theorem refined_key_is_new (weight : I → ℕ) (known current : Finset I) :
    ¬ ∃ earlier, ordinal weight earlier < ordinal weight current ∧
      earlier ∩ (known ∪ current) = current ∩ (known ∪ current) := by
  rw [key_seen_iff]
  have sub : current ⊆ known ∪ current := Finset.subset_union_right
  rw [Finset.inter_eq_left.mpr sub]
  exact Nat.lt_irrefl _

/-- A first mismatch strictly grows the selected set, and every
selected coordinate still has a genuine essentiality witness. -/
theorem discovery_step (weight : I → ℕ) (positive : ∀ i, 0 < weight i)
    (row : Finset I → Row) (known current : Finset I) (expected : Row)
    (seen : ordinal weight (current ∩ known) < ordinal weight current)
    (oldEssential : ∀ i ∈ known, Essential row i)
    (agreesEarlier : ∀ a, ordinal weight a < ordinal weight current →
      a ∩ known = current ∩ known → row a = expected)
    (mismatch : row current ≠ expected) :
    known ⊂ known ∪ current ∧ ∀ i ∈ known ∪ current, Essential row i := by
  constructor
  · refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left, ?_⟩
    intro eq
    have sub : current ⊆ known := eq.symm ▸ Finset.subset_union_right
    rw [Finset.inter_eq_left.mpr sub] at seen
    exact (Nat.lt_irrefl _ seen).elim
  · intro i mem
    by_cases old : i ∈ known
    · exact oldEssential i old
    · have set := (Finset.mem_union.mp mem).resolve_left old
      exact mismatch_adds_essential weight positive row known current expected
        agreesEarlier mismatch i (Finset.mem_sdiff.mpr ⟨set, old⟩)

end OrderedSelectorProof

theorem solution {I Row : Type} [DecidableEq I] (weight : I → ℕ) (positive : ∀ i, 0 < weight i)
    (row : Finset I → Row) (known current : Finset I) (expected : Row)
    (seen : (∑ j ∈ (current ∩ known), weight j) < (∑ j ∈ current, weight j))
    (oldEssential : ∀ i ∈ known, (∃ a b : Finset I, (∀ j, j ≠ i → (j ∈ a ↔ j ∈ b)) ∧ row a ≠ row b))
    (agreesEarlier : ∀ a, (∑ j ∈ a, weight j) < (∑ j ∈ current, weight j) →
      a ∩ known = current ∩ known → row a = expected)
    (mismatch : row current ≠ expected) :
    known ⊂ known ∪ current ∧ ∀ i ∈ known ∪ current, (∃ a b : Finset I, (∀ j, j ≠ i → (j ∈ a ↔ j ∈ b)) ∧ row a ≠ row b) := by
  exact OrderedSelectorProof.discovery_step weight positive row known current expected seen oldEssential agreesEarlier mismatch

#print axioms solution
