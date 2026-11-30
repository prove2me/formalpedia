-- Prove2me | Theorems.hex_37.hex_ed.Thm_GlobalTheory_IwNear_J_sq
-- name    : GlobalTheory.IwNear.J_sq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:28:20.991908+00:00
-- url     : https://prove2.me/theorems/37edb62e-f3e8-55d4-9cc0-4d6689b580b3
-- title:
--   Iw Near: J sq
-- statement:
--   The Iw Near construction uses the J sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IwasawaFactorsNearOneGivenCompactFactor.lean#L14-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IwasawaFactorsNearOneGivenCompactFactor.lean#L14-L19

import Mathlib
import Definitions.hex_f5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetHsBall
import Definitions.hex_95.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicFlagRadicalLowersLeviKeepsStatement
import Definitions.hex_74.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TraceLoweringMulKeepingIsotropicFlagStatement
import Definitions.hex_ca.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaFactorsNearOneGivenCompactFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.IwConst
open GlobalTheory GlobalTheory.IwNear
open GlobalTheory.FlagLeviGroup
variable {n : ℕ} {ε : Fin n → Bool}

theorem GlobalTheory.IwNear.J_sq : Formalism.REAL.Jm ε * Formalism.REAL.Jm ε = 1 := by sorry
