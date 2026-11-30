-- Prove2me | Theorems.hex_2c.hex_d8.Thm_GlobalTheory_PolarU_SinhcPres_hasSum_sAd
-- name    : GlobalTheory.PolarU.SinhcPres.hasSum_sAd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:27:30.471063+00:00
-- url     : https://prove2.me/theorems/2cd84615-2f1f-5418-994e-1579cebdfebd
-- title:
--   Sinhc Pres: has Sum s Ad
-- statement:
--   The Sinhc Pres construction uses the has Sum s Ad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SinhcAdjointApplyMatrixUpperRightBlockElementP.lean#L50-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SinhcAdjointApplyMatrixUpperRightBlockElementP.lean#L50-L66

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_cb.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousExptPY
import Definitions.hex_7a.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SinhcAdjointApplyMatrixUpperRightBlockElementP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PolarU GlobalTheory.PolarU.SinhcPres
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.PolarU Matrix MeasureTheory
variable {p q : ℕ}

theorem GlobalTheory.PolarU.SinhcPres.hasSum_sAd (Y V : Mat p q) (a b : Ix p q) :
    HasSum (fun k : ℕ => (((2 * k + 1).factorial : ℂ)⁻¹) * (adMat Y ^ (2 * k) *ᵥ vecM V) (a, b))
      (sAd Y V a b) := by sorry
