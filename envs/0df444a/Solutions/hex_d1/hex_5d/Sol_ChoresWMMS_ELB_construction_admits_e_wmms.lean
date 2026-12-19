-- Prove2me | solution 1 for ChoresWMMS.ELB.construction_admits_e_wmms
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T04:59:59.266481+00:00
-- url     : https://prove2.me/submissions/1d33cbab-666c-48f1-aa98-79ff2f141db9

import Theorems.hex_77.hex_c1.Thm_ChoresWMMS_ELB_ratio_upper_bound
import Theorems.hex_45.hex_34.Thm_ChoresWMMS_ELB_theorem_5_2

open Finset ChoresWMMS ChoresWMMS.ELB

theorem solution (t : ℕ) (ht : 4 ≤ t) (K : ℕ) [NeZero K] (hK : t + 1 ≤ K) :
    ∃ A : Node K → Node K, IsApproxWMMS (inst t K) (Real.exp 1) A := by
  obtain ⟨A, hA⟩ := ratio_upper_bound t ht K hK
  have hV := (theorem_5_2 t ht K hK).2.1
  have hW : ∀ j, 0 ≤ WMMS (inst t K) j := by
    intro j
    unfold WMMS
    apply mul_nonneg (hV.1 j).le
    apply le_inf'
    intro B _
    apply le_trans _ (le_sup' (fun k => (inst t K).cost j (bundle B k) / (inst t K).w k) (mem_univ j))
    exact div_nonneg (sum_nonneg (fun e _ => hV.2 j e)) (hV.1 j).le
  have ht0 : (0 : ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hg : g t ^ (t - 1) ≤ Real.exp 1 := by
    unfold g
    have h1 : 1 + 1 / (t : ℝ) ≤ Real.exp (1 / t) := by
      have := Real.add_one_le_exp (1 / (t : ℝ)); linarith
    have h0 : 0 ≤ 1 + 1 / (t : ℝ) := by positivity
    calc (1 + 1 / (t : ℝ)) ^ (t - 1) ≤ Real.exp (1 / t) ^ (t - 1) := pow_le_pow_left₀ h0 h1 _
      _ = Real.exp ((t - 1 : ℕ) * (1 / t)) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp 1 := by
        apply Real.exp_le_exp.mpr
        rw [mul_one_div, div_le_one ht0]
        exact_mod_cast Nat.sub_le t 1
  exact ⟨A, fun i => le_trans (hA i) (mul_le_mul_of_nonneg_right hg (hW i))⟩
