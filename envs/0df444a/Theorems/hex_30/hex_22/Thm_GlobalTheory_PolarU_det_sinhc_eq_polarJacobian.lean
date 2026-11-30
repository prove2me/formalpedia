-- Prove2me | Theorems.hex_30.hex_22.Thm_GlobalTheory_PolarU_det_sinhc_eq_polarJacobian
-- name    : GlobalTheory.PolarU.det_sinhc_eq_polarJacobian
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T14:08:24.557669+00:00
-- url     : https://prove2.me/theorems/30221d36-e4a3-5920-9993-11d8e1b8dda8
-- title:
--   Polar U: det sinhc eq polar Jacobian
-- statement:
--   The Polar U construction uses the det sinhc eq polar Jacobian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DetSinhcAdjointUpperRightCoordEqPolJ.lean#L39-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DetSinhcAdjointUpperRightCoordEqPolJ.lean#L39-L105

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_cb.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousExptPY
import Definitions.hex_7d.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetComplexification
import Definitions.hex_27.hex_06.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetSinhcAdjointUpperRightCoordEqPolJ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PolarU
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.PolarU Matrix MeasureTheory

theorem GlobalTheory.PolarU.det_sinhc_eq_polarJacobian (p q : ℕ) (Y : Mat p q)
    (hY : ∀ C : Fin p → Fin q → ℂ, sAd Y (pY C) = pY (sP Y C)) :
    LinearMap.det (sP Y) = polJ Y := by sorry
