-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NineStatements_RefChartDisc_log_norm_eq_re_6e9d55599929
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:39:00.86398+00:00
-- url     : https://prove2.me/submissions/e6d6a331-cc69-43be-acf0-52045cb0407a

import Mathlib
import Definitions.hex_5f.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StRefChartDisc
import Definitions.hex_5f.hex_80.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffMulOfTsupport
import Definitions.hex_b0.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PRefChartDisc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree Filter Topology
open ReciprocityTheory.AnForm.M (IsCompatChart FinHolAtlas)
namespace GroundTheory.Heights₂.Heights.NineStatements
namespace RefChartDisc
theorem _root_.solution {F : ℂ → ℂ} (hF : AnalyticAt ℂ F 0) (h0 : F 0 ≠ 0) :
    ∃ L : ℂ → ℂ, AnalyticAt ℂ L 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ), Real.log ‖F s‖ = (L s).re := by
  refine ⟨fun s => Complex.log (F s / F 0) + (Real.log ‖F 0‖ : ℂ), ?_, ?_⟩
  · refine ((hF.div analyticAt_const h0).clog ?_).add analyticAt_const
    show F 0 / F 0 ∈ Complex.slitPlane
    rw [div_self h0]
    exact Complex.one_mem_slitPlane
  · filter_upwards [hF.continuousAt.eventually_ne h0] with s hs
    rw [Complex.add_re, Complex.log_re, Complex.ofReal_re, norm_div,
      Real.log_div (norm_ne_zero_iff.mpr hs) (norm_ne_zero_iff.mpr h0)]
    ring
end RefChartDisc
end GroundTheory.Heights₂.Heights.NineStatements
