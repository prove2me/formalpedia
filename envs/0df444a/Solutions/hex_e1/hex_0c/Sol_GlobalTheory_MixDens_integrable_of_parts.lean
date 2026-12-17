-- Prove2me | solution 1 for GlobalTheory.MixDens.integrable_of_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T08:49:53.354238+00:00
-- url     : https://prove2.me/submissions/990f8b33-88cf-45d0-bf1b-01dc325c9b4c

import Mathlib
import Definitions.hex_eb.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqCurve
import Definitions.hex_4c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjacentPullPull
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_3e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedSubsetPartitionNull
import Definitions.hex_8a.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticVarietyPartitionDensity
import Definitions.hex_a7.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticDensityPushforwardIntegral
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_2e.hex_d4.Thm_ReciprocityTheory_L2DbarEstimates_F_dens


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Points GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.ArInt GlobalTheory.MixDens GlobalTheory.CovTest
open GlobalTheory.FlagFibre (Low uni dens)
open ReciprocityTheory.L2DbarEstimates (V cHess)
open scoped ContDiff ComplexOrder Classical
open GlobalTheory GlobalTheory.MixDens
namespace GlobalTheory.MixDens
theorem _root_.solution {α : Type} [MeasurableSpace α] {μ : Measure α} {F : α → ℝ}
    (hF : AEStronglyMeasurable F μ) (h₁ : ∫⁻ v, ENNReal.ofReal (F v) ∂μ ≠ ⊤)
    (h₂ : ∫⁻ v, ENNReal.ofReal (-F v) ∂μ ≠ ⊤) : Integrable F μ := by
  refine ⟨hF, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  calc ∫⁻ v, ENNReal.ofReal ‖F v‖ ∂μ ≤ ∫⁻ v, (ENNReal.ofReal (F v) + ENNReal.ofReal (-F v)) ∂μ := by
        refine lintegral_mono fun v => ?_
        rcases abs_choice (F v) with h | h <;> rw [Real.norm_eq_abs, h]
        · exact le_self_add
        · exact le_add_self
    _ = ∫⁻ v, ENNReal.ofReal (F v) ∂μ + ∫⁻ v, ENNReal.ofReal (-F v) ∂μ :=
        lintegral_add_left' hF.aemeasurable.ennreal_ofReal _
    _ < ⊤ := ENNReal.add_lt_top.2 ⟨h₁.lt_top, h₂.lt_top⟩
end GlobalTheory.MixDens
