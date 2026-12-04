-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.dZ_conj_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T18:24:04.734154+00:00
-- url     : https://prove2.me/submissions/f4c2b89e-4eb2-4036-92a3-dde10e00331a

import Definitions.hex_79.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_cut_GCore_GTConnCut
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Definitions.hex_61.hex_f4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTConnGaugeB
import Theorems.hex_ea.hex_2e.Thm_Formalism_FourierDecayAlt_P_CutMP_Gauge_GC_ann_open
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.P.MAx1.An
open scoped ComplexConjugate
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
noncomputable section
section gaugeCalc
variable (P : M.Par)
private theorem star_mul_self_eq_one_of_norm_eq_one {z : ℂ} (h : ‖z‖ = 1) : star z * z = 1 := by
  calc star z * z = (starRingEnd ℂ) z * z := rfl
    _ = ((‖z‖ : ℝ) : ℂ) ^ 2 := Complex.conj_mul' _
    _ = 1 := by rw [h]; norm_num
end gaugeCalc
end
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
end

set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.P.MAx1.An
open scoped ComplexConjugate
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
noncomputable section
variable (P : M.Par)
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
theorem _root_.solution {u : ℂ → ℂ} (hu : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u (Ann P))
    (h1 : ∀ ζ ∈ Ann P, ‖u ζ‖ = 1) {ζ : ℂ} (hζ : ζ ∈ Ann P) :
    NF.dZ (fun w => star (u w)) ζ = -(star (u ζ)) ^ 2 * NF.dZ u ζ ∧
      NF.dZb (fun w => star (u w)) ζ = -(star (u ζ)) ^ 2 * NF.dZb u ζ := by
  have hd : DifferentiableAt ℝ u ζ :=
    (hu.differentiableOn (by first | simp | exact_mod_cast le_top)).differentiableAt
      ((ann_open P).mem_nhds hζ)
  have hstar : ∀ h : ℂ, fderiv ℝ (fun w => star (u w)) ζ h = star (fderiv ℝ u ζ h) := by
    intro h
    first
    | (rw [fderiv_star]; rfl)
    | (rw [(hd.hasFDerivAt.star).fderiv]; rfl)
  have hconst : (fun w => u w * star (u w)) =ᶠ[nhds ζ] fun _ => (1 : ℂ) := by
    filter_upwards [(ann_open P).mem_nhds hζ] with w hw
    rw [mul_comm]
    exact star_mul_self_eq_one_of_norm_eq_one (h1 w hw)
  have hD : ∀ h : ℂ, u ζ * star (fderiv ℝ u ζ h) + star (u ζ) * fderiv ℝ u ζ h = 0 := by
    intro h
    have h2 := congrArg (fun L : ℂ →L[ℝ] ℂ => L h)
      ((fderiv_mul hd hd.star).symm.trans (hconst.fderiv_eq.trans (fderiv_const_apply _)))
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      ContinuousLinearMap.zero_apply] at h2
    rw [hstar] at h2
    exact h2
  have hN : star (u ζ) * u ζ = 1 := star_mul_self_eq_one_of_norm_eq_one (h1 ζ hζ)
  have hc : ∀ h : ℂ, star (fderiv ℝ u ζ h) = -(star (u ζ)) ^ 2 * fderiv ℝ u ζ h := by
    intro h
    linear_combination (star (u ζ)) * hD h - star (fderiv ℝ u ζ h) * hN
  constructor
  · simp only [NF.dZ]
    rw [hstar, hstar, hc, hc]
    ring
  · simp only [NF.dZb]
    rw [hstar, hstar, hc, hc]
    ring
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC
