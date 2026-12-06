-- Prove2me | Theorems.hex_2d.hex_d8.Thm_GlobalTheory_JSW_smul_fderiv_chart_comp
-- name    : GlobalTheory.JSW.smul_fderiv_chart_comp
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T17:50:33.397108+00:00
-- url     : https://prove2.me/theorems/2dd8b9f4-c7db-5d21-b2ff-10ba0115177c
-- title:
--   JSW: smul fderiv chart comp
-- statement:
--   The JSW construction uses the smul fderiv chart comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IntegralFderivChartEqOf.lean#L29-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IntegralFderivChartEqOf.lean#L29-L44

import Mathlib
import Definitions.hex_c9.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumLieCoord
import Definitions.hex_ba.hex_33.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MeasurableCompInfGL
import Definitions.hex_8c.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralFderivChartEqOf
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.JSW
noncomputable section
open GlobalTheory GlobalTheory.JSW
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.JSW.smul_fderiv_chart_comp (φ : Sm E a) (g : GA E a) (y : GL (Fin a) (Cinf E)) (c : ℂ) :
    c • (fderiv ℝ (chart φ.1 g) (toL y.val)).comp (rmul (toL y.val)) =
      ∑ p, (c * adCoef y p * (lie E a (lieBasis E a p.1) φ).1 (g * infGL E a y)) • lieCoord E a p.2 := by sorry
