-- Prove2me | solution 1 for SubmodGAPRandOrder.theorem_4_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:45:58.079143+00:00
-- url     : https://prove2.me/submissions/54771240-7b31-4954-8a2c-79cd7c98ec8c

import Theorems.hex_48.hex_55.Thm_SubmodGAPRandOrder_lemma_A_1
import Theorems.hex_ea.hex_4d.Thm_SubmodGAPRandOrder_lemma_A_2
import Theorems.hex_e1.hex_4a.Thm_SubmodGAPRandOrder_subMatching_realized_value
import Theorems.hex_6d.hex_b2.Thm_SubmodGAPRandOrder_subMatching_feasible
open Filter Topology SubmodGAPRandOrder

theorem solution :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ (n p : ℕ) (G : MatchingInstance n p) (msub : MatchSubroutine n p) (β : ℝ),
        0 ≤ β → β ≤ 1 → IsMatchApproxSubroutine msub β →
        (∀ r ∈ (matchRunDist G msub (matchThreshold n)).support,
          G.IsMatching (alg3Out (matchThreshold n) r)) ∧
        (β * ((Real.sqrt 2 - 1) * Real.exp (Real.sqrt 2 - 2)) - ε n) * G.optMatch ≤
          expect (matchRunDist G msub (matchThreshold n))
            (fun r => G.f (alg3Out (matchThreshold n) r)) := by
  let a := Real.exp (Real.sqrt 2 - 2)
  let c := a * (Real.sqrt 2 - 1)
  have hthreshold (n : ℕ) : matchThreshold n = ⌊a * n⌋₊ := by
    unfold matchThreshold a
    rw [show (2:ℝ) - Real.sqrt 2 = -(Real.sqrt 2-2) by ring, Real.exp_neg,div_inv_eq_mul,mul_comm]
  have ha : 1/2 < a := by
    have h : 2 - Real.sqrt 2 < Real.log 2 := by
      nlinarith [Real.log_two_gt_d9, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg 2]
    have h' := Real.exp_lt_exp.mpr h
    rw [Real.exp_log (by norm_num),show (2:ℝ) - Real.sqrt 2 = -(Real.sqrt 2-2) by ring,Real.exp_neg] at h'
    change a⁻¹ < 2 at h'
    have hpos : 0 < a := Real.exp_pos _
    rw [inv_eq_one_div,div_lt_iff₀ hpos] at h'
    linarith
  have hratio : Tendsto (fun n : ℕ => (matchThreshold n : ℝ)/n) atTop (𝓝 a) := by
    simp only [hthreshold]
    exact (tendsto_nat_floor_mul_div_atTop (Real.exp_pos _).le).comp tendsto_natCast_atTop_atTop
  have hlarge : ∀ᶠ n : ℕ in atTop, n ≤ 2*matchThreshold n := by
    filter_upwards [hratio.eventually (lt_mem_nhds ha), eventually_ge_atTop 1] with n hr hn
    have hn' : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    rw [lt_div_iff₀ hn'] at hr
    exact_mod_cast (show (n:ℝ) ≤ 2*(matchThreshold n : ℝ) by linarith)
  obtain ⟨δ,hδ,hbound⟩ := lemma_A_2
  let ε (n : ℕ) := if n ≤ 2*matchThreshold n then |δ n| else |c|
  refine ⟨ε,(show Tendsto (fun n => |δ n|) atTop (𝓝 0) by simpa using hδ.abs).congr' ?_,?_⟩
  · filter_upwards [hlarge] with n hn using (if_pos hn).symm
  intro n p G sub β h0 h1 hs
  refine ⟨subMatching_feasible G sub β hs _,?_⟩
  have hnon (S) : 0 ≤ G.f S := G.f_nms.1 ▸ G.f_nms.2.1 _ _ (Finset.empty_subset S)
  have hopt : 0 ≤ G.optMatch := by
    unfold MatchingInstance.optMatch MatchingInstance.optMatchOn
    exact (hnon ∅).trans (Finset.le_sup' _ (by simpa using G.isMatchingOn_empty Finset.univ))
  change (β*((Real.sqrt 2-1)*a) - ε n)*G.optMatch ≤ _
  rw [mul_comm (Real.sqrt 2-1) a]
  change (β*c - ε n)*G.optMatch ≤ _
  by_cases hn : n ≤ 2*matchThreshold n
  · have h := (lemma_A_1 G sub β h0 h1 hs _ hn).trans (subMatching_realized_value G sub β h0 h1 hs _ hn)
    apply le_trans _ h
    apply mul_le_mul_of_nonneg_right _ hopt
    have hb : c - δ n ≤ fBound n (matchThreshold n) := by simpa only [hthreshold] using hbound n
    have hd := (mul_le_mul_of_nonneg_left (le_abs_self (δ n)) h0).trans
      (by simpa using mul_le_mul_of_nonneg_right h1 (abs_nonneg (δ n)))
    simp only [ε,if_pos hn]
    linarith [mul_le_mul_of_nonneg_left hb h0]
  · apply le_trans _ (Finset.sum_nonneg (fun r _ => mul_nonneg ENNReal.toReal_nonneg (hnon _)))
    apply mul_nonpos_of_nonpos_of_nonneg _ hopt
    simp only [ε,if_neg hn, sub_nonpos]
    exact (mul_le_mul_of_nonneg_left (le_abs_self c) h0).trans (by simpa using mul_le_mul_of_nonneg_right h1 (abs_nonneg c))
