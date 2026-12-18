-- Prove2me | solution 1 for UnionShapley.lemma_26
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-18T03:16:01.725503+00:00
-- url     : https://prove2.me/submissions/4f125cc7-759b-4b7f-8581-2cbb8211ed21

import Definitions.hex_a6.hex_b0.Def_UnionShapley_Core
namespace UnionShapley

/-- Kępczyński–Skibski, Lemma 26. -/
theorem _root_.solution (φ : GroupValue) (ψ : PlayerValue)
    (p : ℕ → ℕ → ℝ) (p' : ℕ → ℝ)
    (hp : AdmissibleWeights p) (hφ : RepresentsGroupWeights φ p)
    (hψc : IsConsistentSemivalue ψ) (hψ : PlayerDividendRepresentation ψ p') :
    ExtendsPlayerValue φ ψ ↔ ∀ t, 1 ≤ t → p t 1 = p' t := by
  have hdiv : ∀ (N : Finset ℕ), N.Nonempty → ∀ T ∈ N.powerset,
      dividend (unanimity N) T = if T = N then 1 else 0 := by
    intro N hNne T hTN
    rw [Finset.mem_powerset] at hTN
    unfold dividend unanimity
    dsimp only
    split_ifs with hEq
    · rw [hEq, Finset.sum_eq_single N]
      · simp [hNne]
      · intro U hU hUN
        have hnot : ¬ N ⊆ U := fun hNU => hUN (Finset.Subset.antisymm (Finset.mem_powerset.mp hU) hNU)
        simp [hnot]
      · intro hNmem
        exact absurd (Finset.mem_powerset.mpr Finset.Subset.rfl) hNmem
    · refine Finset.sum_eq_zero fun U hU => ?_
      have hnot : ¬ N ⊆ U := fun hNU => hEq (Finset.Subset.antisymm hTN (hNU.trans (Finset.mem_powerset.mp hU)))
      simp [hnot]
  constructor
  · intro hext t ht
    let N : Finset ℕ := Finset.range t
    have hNcard : N.card = t := Finset.card_range t
    have hNne : N.Nonempty := Finset.card_pos.mp (by omega)
    have h0 : 0 ∈ N := Finset.mem_range.mpr (by omega)
    have hEq := hext N (unanimity N) 0 h0
    rw [hφ N (unanimity N) {0} (Finset.singleton_subset_iff.mpr h0) (Finset.singleton_nonempty 0),
        hψ N (unanimity N) 0 h0] at hEq
    have hlhs : ∑ T ∈ N.powerset.filter (fun T => ({0} ∩ T).Nonempty),
        p T.card ({0} ∩ T).card * dividend (unanimity N) T = p t 1 := by
      rw [Finset.sum_eq_single N]
      · have h0N : ({0} ∩ N : Finset ℕ) = {0} := by
          ext x; simp [h0]
        rw [hdiv N hNne N (Finset.mem_powerset.mpr Finset.Subset.rfl), if_pos rfl, h0N]
        simp [hNcard]
      · intro T hT hTN
        rw [Finset.mem_filter] at hT
        rw [hdiv N hNne T hT.1, if_neg hTN, mul_zero]
      · intro hNmem
        exfalso; apply hNmem
        rw [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨Finset.Subset.rfl, ⟨0, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self 0, h0⟩⟩⟩
    have hrhs : ∑ T ∈ N.powerset.filter (fun T => 0 ∈ T),
        p' T.card * dividend (unanimity N) T = p' t := by
      rw [Finset.sum_eq_single N]
      · rw [hdiv N hNne N (Finset.mem_powerset.mpr Finset.Subset.rfl), if_pos rfl]
        simp [hNcard]
      · intro T hT hTN
        rw [Finset.mem_filter] at hT
        rw [hdiv N hNne T hT.1, if_neg hTN, mul_zero]
      · intro hNmem
        exfalso; apply hNmem
        rw [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨Finset.Subset.rfl, h0⟩
    rw [hlhs, hrhs] at hEq
    exact hEq
  · intro hp_eq N v i hi
    rw [hφ N v {i} (Finset.singleton_subset_iff.mpr hi) (Finset.singleton_nonempty i),
        hψ N v i hi]
    have hfilt : N.powerset.filter (fun T => ({i} ∩ T).Nonempty) =
        N.powerset.filter (fun T => i ∈ T) := by
      ext T; simp [Finset.Nonempty]
    rw [hfilt]
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [Finset.mem_filter] at hT
    have hiT : i ∈ T := hT.2
    have hinter : ({i} ∩ T : Finset ℕ) = {i} := by ext x; simp [hiT]
    have hcard : 1 ≤ T.card := Finset.card_pos.mpr ⟨i, hiT⟩
    rw [hinter, Finset.card_singleton, hp_eq T.card hcard]

end UnionShapley

