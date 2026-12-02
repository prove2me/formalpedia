-- Prove2me | solution 1 for DeGiorgi.moserExactRegTestPow_deriv_bounded
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:40:50.267162+00:00
-- url     : https://prove2.me/submissions/48ece55b-6783-42fd-b6d2-cf245e570fe4

import Definitions.hex_0d.hex_f1.Def_DeGiorgi_MoserIteration_CutoffPrep_Basics
import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
import Theorems.hex_9e.hex_4f.Thm_DeGiorgi_moserExactInput_eq_top_of_top_le
import Theorems.hex_88.hex_20.Thm_DeGiorgi_moserExactRegTestPow_contDiff
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_75.hex_16.Thm_P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827
attribute [local simp] DeGiorgi.EllipticCoeff.ellipticityRatio_def
attribute [local simp] DeGiorgi.NormalizedEllipticCoeff.lam_eq_one
attribute [local simp] DeGiorgi.matMulE_apply
attribute [local simp] DeGiorgi.matMulE_ofLp
attribute [local simp] P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827



set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
namespace DeGiorgi
theorem _root_.solution
    {ε N p : ℝ} (hε : 0 < ε) (hN : 0 ≤ N) :
    ∃ M, ∀ t, |deriv (moserExactRegTestPow ε N p) t| ≤ M := by
  have h1 : ContDiff ℝ 1 (moserExactRegTestPow ε N p) :=
    (moserExactRegTestPow_contDiff (ε := ε) (N := N) (p := p) hε hN).of_le (by simp)
  have hcont : Continuous (deriv (moserExactRegTestPow ε N p)) := h1.continuous_deriv_one
  obtain ⟨M, -, hM_max⟩ := (isCompact_Icc (a := (-ε / 2 : ℝ)) (b := N + 1)).exists_isMaxOn
    (Set.nonempty_Icc.2 (by linarith : (-ε / 2 : ℝ) ≤ N + 1)) hcont.norm.continuousOn
  have hbound : ∀ t : ℝ, ‖deriv (moserExactRegTestPow ε N p) t‖ ≤ ‖deriv (moserExactRegTestPow ε N p) M‖ := by
    intro t
    by_cases ht0 : t < -ε / 2
    · have hloc : moserExactRegTestPow ε N p =ᶠ[nhds t] fun _ => (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds ht0] with y hy
        have hσL : moserExactLeftTransition ε y = 0 := by
          apply Real.smoothTransition.zero_of_nonpos
          have : 1 + (2 / ε) * y ≤ 0 := by
            have hcoeff_nonneg : 0 ≤ 2 / ε := by positivity
            have hmul : (2 / ε) * y ≤ (2 / ε) * (-ε / 2) :=
              mul_le_mul_of_nonneg_left hy.le hcoeff_nonneg
            have hEq : (2 / ε) * (-ε / 2) = (-1 : ℝ) := by
              field_simp [hε.ne']
            linarith [hmul, hEq]
          exact this
        have hσR : Real.smoothTransition (N + 1 - y) = 1 := by
          apply Real.smoothTransition.one_of_one_le
          have hy_lt : y < -ε / 2 := hy
          have hy_le0 : y ≤ 0 := by linarith
          have : 1 ≤ N + 1 - y := by linarith
          exact this
        simp [moserExactRegTestPow, moserExactInput, hσL, hσR]
      rw [hloc.deriv_eq, deriv_const, norm_zero]
      exact norm_nonneg _
    · by_cases ht1 : N + 1 < t
      · have hconst :
            moserExactRegTestPow ε N p =ᶠ[nhds t]
              fun _ => (ε + N) ^ (p - 1) - ε ^ (p - 1) := by
          filter_upwards [Ioi_mem_nhds ht1] with y hy
          rw [moserExactRegTestPow, moserExactInput_eq_top_of_top_le (ε := ε) (N := N) hy.le]
        rw [hconst.deriv_eq, deriv_const, norm_zero]
        exact norm_nonneg _
      · push_neg at ht0 ht1
        exact Filter.eventually_principal.mp hM_max t (Set.mem_Icc.2 ⟨ht0, ht1⟩)
  refine ⟨‖deriv (moserExactRegTestPow ε N p) M‖, ?_⟩
  intro t
  exact (Real.norm_eq_abs _).ge.trans (hbound t)
end DeGiorgi
