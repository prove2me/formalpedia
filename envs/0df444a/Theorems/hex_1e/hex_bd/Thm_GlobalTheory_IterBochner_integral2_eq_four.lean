-- Prove2me | Theorems.hex_1e.hex_bd.Thm_GlobalTheory_IterBochner_integral2_eq_four
-- name    : GlobalTheory.IterBochner.integral2_eq_four
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:44:19.590487+00:00
-- url     : https://prove2.me/theorems/1ebd74b0-ce9f-5d7e-ab6e-90ca508c1057
-- title:
--   Iter Bochner: integral2 eq four
-- statement:
--   The Iter Bochner construction uses the integral2 eq four property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAHaarUnfoldingMeasure.lean#L70-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAHaarUnfoldingMeasure.lean#L70-L89

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_77.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermUnipotentIntegral
import Definitions.hex_f5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAHaarUnfoldingMeasure
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.IterBochner

theorem GlobalTheory.IterBochner.integral2_eq_four {Y Z : Type} [MeasurableSpace Y] [MeasurableSpace Z] (μY : Measure Y) (μZ : Measure Z)
    [SFinite μZ] (q : Y → Z → ℂ) (hq : Measurable fun p : Y × Z => q p.1 p.2)
    (hfin : ∫⁻ y, ∫⁻ z, ‖q y z‖ₑ ∂μZ ∂μY < ⊤) :
    ∫ y, ∫ z, q y z ∂μZ ∂μY =
      (((∫⁻ y, ∫⁻ z, ENNReal.ofReal (q y z).re ∂μZ ∂μY).toReal - (∫⁻ y, ∫⁻ z, ENNReal.ofReal (-(q y z).re) ∂μZ ∂μY).toReal : ℝ) : ℂ) +
      (((∫⁻ y, ∫⁻ z, ENNReal.ofReal (q y z).im ∂μZ ∂μY).toReal - (∫⁻ y, ∫⁻ z, ENNReal.ofReal (-(q y z).im) ∂μZ ∂μY).toReal : ℝ) : ℂ) * Complex.I := by sorry
