-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.DictMeas.ballMeas_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:27:50.965346+00:00
-- url     : https://prove2.me/submissions/adac44b3-5a56-43f7-952b-8b95aee959d6

import Mathlib
import Definitions.hex_ff.hex_5a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GroupDict
import Definitions.hex_88.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsSheetCover
import Definitions.hex_98.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsProved
import Definitions.hex_eb.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_CountingLowerBound_Assembly
import Definitions.hex_36.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PMajorantStabCompact
import Definitions.hex_85.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BallAutomorphismInverseExists
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_8a.hex_13.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MongeAmpereDensityOfBallPotentialStatement
import Definitions.hex_12.hex_52.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MongeAmpereDensityChangeOfVariablesStatement
import Definitions.hex_be.hex_49.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HaarPushforwardEqBallDensity
import Theorems.hex_2a.hex_f8.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_DictMeas_measurable_ballDens
import Theorems.hex_3e.hex_67.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_DictMeas_ballMeas_apply
import Theorems.hex_1d.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_CptOrigin_CuspTieOn_restrict
import Theorems.hex_b1.hex_fb.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_BallInverse_isOpen_ballDom
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GroundTheory.Heights₂.Heights.FiniteCovolume
open scoped ENNReal InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.DictMeas
open scoped Pointwise NNReal
open Measure
variable {Ψ : Type} [Fintype Ψ] {j j' n : ℕ} (q : Ψ × Fin j × Fin j' ≃ Fin n)
open scoped ComplexOrder
namespace GlobalTheory.CompanionTheory.Ar.Cusp.DictMeas
theorem _root_.solution (hne : (ballDom q).Nonempty) : ballMeas q (ballDom q) ≠ 0 := by
  have hD : IsOpen (ballDom q) := BallInverse.isOpen_ballDom q
  rw [ballMeas_apply q hD.measurableSet subset_rfl]
  intro h'
  have h := (lintegral_eq_zero_iff (ENNReal.measurable_ofReal.comp (measurable_ballDens q))).mp h'
  have hF : ∀ᵐ _ ∂(volume.restrict (ballDom q)), False := h.mono fun t ht =>
    (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne' ht
  have h0 : volume.restrict (ballDom q) = 0 := by
    rw [← ae_eq_bot]
    exact Filter.eventually_false_iff_eq_bot.mp hF
  exact (hD.measure_pos volume hne).ne' (Measure.restrict_eq_zero.mp h0)
end GlobalTheory.CompanionTheory.Ar.Cusp.DictMeas
