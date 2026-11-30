-- Prove2me | Theorems.hex_3b.hex_70.Thm_GlobalTheory_T_infiniteGLHaarMeasure_eq_pi_local
-- name    : GlobalTheory.T.infiniteGLHaarMeasure_eq_pi_local
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T14:28:21.971522+00:00
-- url     : https://prove2.me/theorems/3b702354-d612-57ba-b81f-37a4f700f3fb
-- title:
--   T: infinite GLHaar Measure eq pi local
-- statement:
--   The T construction uses the infinite GLHaar Measure eq pi local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/InfiniteGLHaarMeasureEqPiLocalStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/InfiniteGLHaarMeasureEqPiLocalStatement.lean#L6-L7

import Mathlib
import Definitions.hex_da.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InfiniteGLHaarMeasureEqPiLocal
import Definitions.hex_02.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SigmaFiniteOfRealSmul
import Definitions.hex_8e.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InfiniteGLHaarMeasureEqPiLocalStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.LeviIso
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.infiniteGLHaarMeasure_eq_pi_local : ∀ (E : Type) [Field E] [NumberField E] (j : ℕ), haarGL E j = (Measure.pi fun _ : InfinitePlace E => haarLoc j : Measure (InfinitePlace E → Fin j → Fin j → ℂ)) := by sorry
