-- Prove2me | solution 1 for OneOfManyCC.lemma_3_6
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T02:49:16.160879+00:00
-- url     : https://prove2.me/submissions/4c37852d-7acf-4c4b-b750-edb4a631bb43

import Mathlib
import Definitions.hex_66.hex_e1.Def_OneOfManyCC_mass
import Theorems.hex_71.hex_85.Thm_AGT_zero_sum_minimax

section
namespace OneOfManyCC

theorem chk_lemma_3_6 {H Z : Type} [Fintype H] [Nonempty H] [Fintype Z] [Nonempty Z]
    (C : H → Z → Prop) (δ : ℝ)
    (h : ∀ π ∈ stdSimplex ℝ Z, ∃ H₀ : H, δ ≤ mass π {z | C H₀ z}) :
    ∃ Λ ∈ stdSimplex ℝ H, ∀ z, δ ≤ mass Λ {H₀ | C H₀ z} := by
  classical
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card H = m + 1 :=
    ⟨Fintype.card H - 1, (Nat.succ_pred_eq_of_pos Fintype.card_pos).symm⟩
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card Z = n + 1 :=
    ⟨Fintype.card Z - 1, (Nat.succ_pred_eq_of_pos Fintype.card_pos).symm⟩
  let eH : H ≃ Fin (m + 1) := Fintype.equivFinOfCardEq hm
  let eZ : Z ≃ Fin (n + 1) := Fintype.equivFinOfCardEq hn
  let M : Matrix (Fin (m + 1)) (Fin (n + 1)) ℝ :=
    fun i j => if C (eH.symm i) (eZ.symm j) then 1 else 0
  obtain ⟨p, hp, q, hq, h1, h2, -⟩ := AGT.zero_sum_minimax M
  -- the column strategy as a distribution on Z
  have hπ : (fun z => q (eZ z)) ∈ stdSimplex ℝ Z := by
    refine ⟨fun z => hq.1 _, ?_⟩
    rw [Equiv.sum_comp eZ q]; exact hq.2
  obtain ⟨H₀, hH₀⟩ := h _ hπ
  have hmassπ : mass (fun z => q (eZ z)) {z | C H₀ z} = (M.mulVec q) (eH H₀) := by
    unfold mass
    simp only [Matrix.mulVec, dotProduct, M]
    rw [← Equiv.sum_comp eZ.symm]
    simp [Set.indicator, mul_comm]
  have hpure : (Pi.single (eH H₀) (1 : ℝ) : Fin (m + 1) → ℝ) ∈ stdSimplex ℝ (Fin (m + 1)) :=
    single_mem_stdSimplex ℝ _
  have h3 := h1 _ hpure
  rw [single_dotProduct, one_mul] at h3
  have hδ : δ ≤ p ⬝ᵥ M.mulVec q := by rw [← hmassπ] at *; linarith
  refine ⟨fun h' => p (eH h'), ⟨fun h' => hp.1 _, ?_⟩, ?_⟩
  · rw [Equiv.sum_comp eH p]; exact hp.2
  · intro z
    have hpure' : (Pi.single (eZ z) (1 : ℝ) : Fin (n + 1) → ℝ) ∈ stdSimplex ℝ (Fin (n + 1)) :=
      single_mem_stdSimplex ℝ _
    have h4 := h2 _ hpure'
    refine hδ.trans (h4.trans (le_of_eq ?_))
    unfold mass
    simp only [Matrix.mulVec, dotProduct, M]
    rw [← Equiv.sum_comp eH.symm]
    simp [Set.indicator, Pi.single_apply, mul_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single (eZ z)]
    · by_cases hc : C (eH.symm i) z <;> simp [hc]
    · intro b _ hb; simp [hb]
    · intro hh; exact absurd (Finset.mem_univ _) hh

end OneOfManyCC
end

theorem solution : type_of% @OneOfManyCC.chk_lemma_3_6 := @OneOfManyCC.chk_lemma_3_6
