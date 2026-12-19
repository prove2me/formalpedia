-- Prove2me | solution 1 for MixedPB.value_greedy_efficient_up_to_one_among_outcomes_containing_preselection
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T08:25:06.464988+00:00
-- url     : https://prove2.me/submissions/6141e596-3b01-44fe-8cb5-ce8d6aef2c3f

import Definitions.hex_8c.hex_d6.Def_MixedPB_ValueGreedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES

set_option autoImplicit false

open MixedPB

namespace VGEffP0

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

lemma sat_eq (I : Instance n P) (μ : P → ℝ) (S : Finset P) :
    ∑ i, voterSatisfaction I μ i S = ∑ q ∈ S, I.cost q * projectValue I μ q := by
  unfold voterSatisfaction
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  unfold projectValue supporters
  have := (I.cost_pos q).ne'
  field_simp

lemma run_mono (I : Instance n P) (μ : P → ℝ) (B : ℝ) (S T : Finset P)
    (h : ValueGreedyRun I μ B S T) : S ⊆ T := by
  induction h with
  | stop _ _ => exact le_rfl
  | step S T p _ _ _ ih => exact (Finset.subset_insert p S).trans ih

lemma claim (I : Instance n P) (μ : P → ℝ) (B : ℝ) (S T : Finset P)
    (h : ValueGreedyRun I μ B S T) :
    T = Finset.univ ∨ ∃ p, p ∉ T ∧
      (∀ q, q ∉ T → projectValue I μ q ≤ projectValue I μ p) ∧
      ∃ M, S ⊆ M ∧ M ⊆ T ∧
        (∀ q ∈ M, q ∉ S → projectValue I μ p ≤ projectValue I μ q) ∧
        B < costSet I M + I.cost p := by
  induction h with
  | stop S hstop =>
      by_cases hU : S = Finset.univ
      · exact Or.inl hU
      · right
        have hne : (Finset.univ \ S).Nonempty := by
          rw [Finset.sdiff_nonempty]
          intro hsub
          exact hU (Finset.eq_univ_of_forall fun x => hsub (Finset.mem_univ x))
        obtain ⟨p, hp, hpmax⟩ := Finset.exists_max_image (Finset.univ \ S)
          (fun q => projectValue I μ q) hne
        have hpS : p ∉ S := (Finset.mem_sdiff.1 hp).2
        exact ⟨p, hpS, fun q hq => hpmax q (by simp [hq]), S, le_rfl, le_rfl,
          fun q hq hqS => absurd hq hqS, hstop p hpS⟩
  | step S T x _ hmax hrest ih =>
      rcases ih with hU | ⟨p, hpT, hpmax, M, hxSM, hMT, hMsup, hcost⟩
      · exact Or.inl hU
      · right
        have hST := run_mono I μ B _ _ hrest
        have hpS : p ∉ S := fun h => hpT (hST (Finset.mem_insert_of_mem h))
        refine ⟨p, hpT, hpmax, ?_⟩
        by_cases haff : costSet I S + I.cost p ≤ B
        · have hpx := hmax p ⟨hpS, haff⟩
          refine ⟨M, (Finset.subset_insert x S).trans hxSM, hMT, fun q hq hqS => ?_, hcost⟩
          by_cases hqx : q = x
          · rw [hqx]; exact hpx
          · exact hMsup q hq (by simp [hqx, hqS])
        · push Not at haff
          exact ⟨S, le_rfl, (Finset.subset_insert x S).trans hST,
            fun q hq hqS => absurd hq hqS, haff⟩

end VGEffP0

open VGEffP0 in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (hμ : ∀ p, 0 ≤ μ p) (B_G : ℝ) (P₀ Q : Finset P)
    (hQ : IsValueGreedyOutcome I μ B_G P₀ Q) :
    (∀ S, P₀ ⊆ S → FeasibleAt I B_G S →
        ∑ i, voterSatisfaction I μ i S ≤ ∑ i, voterSatisfaction I μ i Q) ∨
      ∃ p, p ∉ Q ∧ ∀ S, P₀ ⊆ S → FeasibleAt I B_G S →
        ∑ i, voterSatisfaction I μ i S ≤ ∑ i, voterSatisfaction I μ i (insert p Q) := by
  unfold IsValueGreedyOutcome at hQ
  set w : P → ℝ := fun q => I.cost q * projectValue I μ q with hw
  have hv0 : ∀ q, 0 ≤ projectValue I μ q := fun q => by
    unfold projectValue
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (hμ q)) (I.cost_pos q).le
  have hwnn : ∀ q, 0 ≤ w q := fun q => mul_nonneg (I.cost_pos q).le (hv0 q)
  rcases claim I μ B_G P₀ Q hQ with hU | ⟨p, hpQ, hpmax, M, hP₀M, hMQ, hMsup, hcost⟩
  · left
    intro S _ _
    rw [sat_eq, sat_eq, hU]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (fun q _ _ => hwnn q)
  · right
    refine ⟨p, hpQ, fun S hP₀S hSf => ?_⟩
    set d : ℝ := projectValue I μ p with hd
    have hd0 : 0 ≤ d := hv0 p
    rw [sat_eq, sat_eq, Finset.sum_insert hpQ]
    change ∑ q ∈ S, w q ≤ w p + ∑ q ∈ Q, w q
    rw [← Finset.sum_inter_add_sum_sdiff S Q w, ← Finset.sum_inter_add_sum_sdiff Q S w,
      Finset.inter_comm Q S]
    have hX : ∑ q ∈ S \ Q, w q ≤ d * costSet I (S \ Q) := by
      unfold costSet
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun q hq => ?_
      have hqQ : q ∉ Q := (Finset.mem_sdiff.1 hq).2
      have : projectValue I μ q ≤ d := hpmax q hqQ
      simp only [hw]
      nlinarith [I.cost_pos q]
    have hY : d * costSet I (M \ S) ≤ ∑ q ∈ Q \ S, w q := by
      calc d * costSet I (M \ S) = ∑ q ∈ M \ S, d * I.cost q := by
            unfold costSet; rw [Finset.mul_sum]
        _ ≤ ∑ q ∈ M \ S, w q := by
            refine Finset.sum_le_sum fun q hq => ?_
            have hqS : q ∉ S := (Finset.mem_sdiff.1 hq).2
            have hqP₀ : q ∉ P₀ := fun h => hqS (hP₀S h)
            have : d ≤ projectValue I μ q := hMsup q (Finset.mem_sdiff.1 hq).1 hqP₀
            simp only [hw]
            nlinarith [I.cost_pos q]
        _ ≤ ∑ q ∈ Q \ S, w q :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset_sdiff hMQ le_rfl)
              (fun q _ _ => hwnn q)
    have hc1 : costSet I (S ∩ Q) + costSet I (S \ Q) = costSet I S := by
      unfold costSet; exact Finset.sum_inter_add_sum_sdiff S Q _
    have hc2 : costSet I (M ∩ S) + costSet I (M \ S) = costSet I M := by
      unfold costSet; exact Finset.sum_inter_add_sum_sdiff M S _
    have hc3 : costSet I (M ∩ S) ≤ costSet I (S ∩ Q) := by
      unfold costSet
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun q _ _ => (I.cost_pos q).le)
      intro q hq
      rw [Finset.mem_inter] at hq ⊢
      exact ⟨hq.2, hMQ hq.1⟩
    have hSf' : costSet I S ≤ B_G := hSf
    have hc : costSet I (S \ Q) ≤ costSet I (M \ S) + I.cost p := by linarith
    have hwp : w p = I.cost p * d := rfl
    have := mul_le_mul_of_nonneg_left hc hd0
    nlinarith
