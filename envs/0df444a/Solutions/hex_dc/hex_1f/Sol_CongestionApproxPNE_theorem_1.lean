-- Prove2me | solution 1 for CongestionApproxPNE.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-12T01:36:55.993816+00:00
-- url     : https://prove2.me/submissions/2b20a447-89b0-49c3-a04b-e479ff2c90da

import Theorems.hex_0c.hex_8d.Thm_CongestionApproxPNE_alphaBound_attained
import Theorems.hex_63.hex_1c.Thm_CongestionApproxPNE_gadget_no_approx_pne
import Theorems.hex_a0.hex_83.Thm_CongestionApproxPNE_param_choice_admissible
import Theorems.hex_f5.hex_7a.Thm_CongestionApproxPNE_ratio_bounds

set_option autoImplicit false
open scoped NNReal
open CongestionApproxPNE HarksKlimm.Consistency Filter

private lemma ratio_upper (d n k : ℕ) {w β : ℝ} (hw : 0 ≤ w) (hb : 0 ≤ β) :
    ratioOne d n k w β ≤ (1 + w) ^ d := by
  unfold ratioOne
  apply (div_le_iff₀ (by positivity)).mpr
  have h : 1 ≤ (1 + w) ^ d * (1 + (n : ℝ) * w) ^ k :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith))
      (one_le_pow₀ (le_add_of_nonneg_right (by positivity)))
  rw [mul_add, mul_comm ((1 + w) ^ d) ((n : ℝ) * β)]
  exact add_le_add_left h _

private lemma bound_at_choice (d : ℕ) (hd : 4 ≤ d) :
    min (ratioOne d (nChoice d) (kd d) (wChoice d) (betaChoice d))
        (ratioTwo d (nChoice d) (kd d) (wChoice d) (betaChoice d)) ≤ alphaBound d := by
  obtain ⟨hk,hkd,hw,hw1,hb,hb1⟩ := param_choice_admissible d hd
  have hdp : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hbp : 0 < betaChoice d := by
    unfold betaChoice
    positivity
  unfold alphaBound
  apply le_csSup
  · refine ⟨(2 : ℝ) ^ d, ?_⟩
    rintro _ ⟨n,k,w,β,_,_,hw',hw1',hb',_,_,rfl⟩
    exact (min_le_left _ _).trans ((ratio_upper d n k hw' hb').trans
      (pow_le_pow_left₀ (by positivity) (by linarith) _))
  · exact ⟨nChoice d, kd d, wChoice d, betaChoice d, hk, hkd, hw, hw1, hb, hb1,
      by positivity, rfl⟩

theorem solution :
    (∀ d : ℕ, 2 ≤ d → ∃ (N M : ℕ) (G : Game N M), IsPolyGame d G ∧
      ∀ α : ℝ, 1 ≤ α → α < alphaBound d → ∀ s : G.Profile, ¬ IsApproxPNE G α s) ∧
    (fun d : ℕ => Real.sqrt d / Real.log d) =O[atTop] (fun d : ℕ => alphaBound d) ∧
    (∃ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → Real.sqrt d / (2 * Real.log d) ≤ alphaBound d) := by
  obtain ⟨⟨D,hD⟩,h₂⟩ := ratio_bounds
  have lower : ∀ d : ℕ, max D 4 ≤ d → Real.sqrt d / (2 * Real.log d) ≤ alphaBound d := by
    intro d hd
    obtain ⟨hdD,hd4⟩ := max_le_iff.mp hd
    exact (le_min (hD d hdD) (h₂ d hd4)).trans (bound_at_choice d hd4)
  refine ⟨?_, ?_, max D 4, lower⟩
  · intro d hd
    by_cases h : 1 < alphaBound d
    · obtain ⟨n,k,w,β,hk,hkd,hw,hw1,hb,hb1,_,heq⟩ := alphaBound_attained d hd h
      let v : ℝ≥0 := ⟨w, hw.le⟩
      have hv : 0 < v := NNReal.coe_pos.mp hw
      have hv1 : v ≤ 1 := NNReal.coe_le_coe.mp hw1
      obtain ⟨hpoly,hnone⟩ := gadget_no_approx_pne d n k v hv β hd hk hkd hv1 hb hb1
      refine ⟨_, _, gadget d n k v hv β, hpoly, ?_⟩
      intro α ha hα
      rw [← heq] at hα
      exact hnone α ha (lt_min_iff.mp hα).1 (lt_min_iff.mp hα).2
    · have hp := (gadget_no_approx_pne d 1 1 1 one_pos 1 hd le_rfl (by omega)
        le_rfl zero_le_one le_rfl).1
      exact ⟨_, _, gadget d 1 1 1 one_pos 1, hp, fun _ ha hα => (h (ha.trans_lt hα)).elim⟩
  · refine Asymptotics.isBigO_iff.mpr ⟨2, ?_⟩
    filter_upwards [eventually_ge_atTop (max D 4)] with d hd
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
    have hl := Real.log_nonneg hd1
    have hnn : 0 ≤ Real.sqrt d / Real.log d := by positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hnn, Real.norm_eq_abs]
    calc
      Real.sqrt d / Real.log d = 2 * (Real.sqrt d / (2 * Real.log d)) := by ring
      _ ≤ 2 * |alphaBound d| :=
        mul_le_mul_of_nonneg_left ((lower d hd).trans (le_abs_self _)) (by norm_num)
