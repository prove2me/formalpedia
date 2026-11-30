-- Prove2me | Theorems.hex_31.hex_c2.Thm_GlobalTheory_LatDom_det_mulLin_real
-- name    : GlobalTheory.LatDom.det_mulLin_real
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:24:30.56313+00:00
-- url     : https://prove2.me/theorems/31c2e26f-071e-50fe-917e-90598ad6a486
-- title:
--   Lat Dom: det mul Lin real
-- statement:
--   The Lat Dom construction uses the det mul Lin real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsScalarStableLatticeAutomorphismFundamental.lean#L79-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsScalarStableLatticeAutomorphismFundamental.lean#L79-L83

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_bb.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsScalarStableLatticeAutomorphismFundamental
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
noncomputable section
open GlobalTheory GlobalTheory.LatDom
variable {E : Type} [Field E] [NumberField E] {j : ℕ}

theorem GlobalTheory.LatDom.det_mulLin_real (γ : MatInf E j) :
    LinearMap.det ((mulLin γ).restrictScalars ℝ) = detNorm E j γ ^ j := by sorry
