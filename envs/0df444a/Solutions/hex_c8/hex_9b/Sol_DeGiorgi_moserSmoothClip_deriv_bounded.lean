-- Prove2me | solution 1 for DeGiorgi.moserSmoothClip_deriv_bounded
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:39:07.036285+00:00
-- url     : https://prove2.me/submissions/8b2be4f4-4d87-44e7-82d6-6819a3a2043c

import Definitions.hex_0d.hex_f1.Def_DeGiorgi_MoserIteration_CutoffPrep_Basics
import Definitions.hex_f5.hex_55.Def_DeGiorgi_MoserIteration_CutoffPrep_Profiles
import Theorems.hex_85.hex_62.Thm_DeGiorgi_moserSmoothClip_contDiff
import Theorems.hex_c5.hex_90.Thm_DeGiorgi_moserSmoothClip_eq_zero_of_nonpos
import Theorems.hex_8e.hex_34.Thm_DeGiorgi_moserSmoothClip_eq_top_of_top_le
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
    {ε N : ℝ} (hε : 0 < ε) (hN : 0 ≤ N) :
    ∃ M, ∀ t, |deriv (moserSmoothClip ε N) t| ≤ M := by
  have h1 : ContDiff ℝ 1 (moserSmoothClip ε N) :=
    (moserSmoothClip_contDiff (ε := ε) (N := N) hε).of_le (by simp)
  have hcont : Continuous (deriv (moserSmoothClip ε N)) := h1.continuous_deriv_one
  obtain ⟨M, -, hM_max⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := N + 1)).exists_isMaxOn
    (Set.nonempty_Icc.2 (by linarith : (0 : ℝ) ≤ N + 1)) hcont.norm.continuousOn
  have hbound : ∀ t : ℝ, ‖deriv (moserSmoothClip ε N) t‖ ≤ ‖deriv (moserSmoothClip ε N) M‖ := by
    intro t
    by_cases ht0 : t < 0
    · have hloc : moserSmoothClip ε N =ᶠ[nhds t] fun _ => (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds ht0] with y hy
        exact moserSmoothClip_eq_zero_of_nonpos (ε := ε) (N := N) hε hN hy.le
      rw [hloc.deriv_eq, deriv_const, norm_zero]
      exact norm_nonneg _
    · by_cases ht1 : N + 1 < t
      · have hloc : moserSmoothClip ε N =ᶠ[nhds t] fun _ => N := by
          filter_upwards [Ioi_mem_nhds ht1] with y hy
          exact moserSmoothClip_eq_top_of_top_le (ε := ε) (N := N) hy.le
        rw [hloc.deriv_eq, deriv_const, norm_zero]
        exact norm_nonneg _
      · push_neg at ht0 ht1
        exact Filter.eventually_principal.mp hM_max t (Set.mem_Icc.2 ⟨ht0, ht1⟩)
  refine ⟨‖deriv (moserSmoothClip ε N) M‖, ?_⟩
  intro t
  exact (Real.norm_eq_abs _).ge.trans (hbound t)
end DeGiorgi
