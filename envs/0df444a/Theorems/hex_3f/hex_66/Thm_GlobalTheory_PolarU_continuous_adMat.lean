-- Prove2me | Theorems.hex_3f.hex_66.Thm_GlobalTheory_PolarU_continuous_adMat
-- name    : GlobalTheory.PolarU.continuous_adMat
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:16:58.698355+00:00
-- url     : https://prove2.me/theorems/3f66fca4-6443-51bd-8113-66330980cf85
-- title:
--   Polar U: continuous ad Mat
-- statement:
--   The Polar U construction uses the continuous ad Mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ContinuousPolarCoordinatesJacobian.lean#L50-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ContinuousPolarCoordinatesJacobian.lean#L50-L55

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_cb.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousExptPY
import Definitions.hex_e3.hex_22.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousPolarCoordinatesJacobian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PolarU
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.PolarU Matrix MeasureTheory

theorem GlobalTheory.PolarU.continuous_adMat (p q : ℕ) : Continuous (adMat : Mat p q → _) := by sorry
