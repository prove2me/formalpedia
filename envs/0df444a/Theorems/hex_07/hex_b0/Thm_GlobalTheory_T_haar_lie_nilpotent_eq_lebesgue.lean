-- Prove2me | Theorems.hex_07.hex_b0.Thm_GlobalTheory_T_haar_lie_nilpotent_eq_lebesgue
-- name    : GlobalTheory.T.haar_lie_nilpotent_eq_lebesgue
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T18:03:53.69051+00:00
-- url     : https://prove2.me/theorems/07b08055-983e-5aeb-b64f-0e0c143c0db3
-- title:
--   T: haar lie nilpotent eq lebesgue
-- statement:
--   The T construction uses the haar lie nilpotent eq lebesgue property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HaarLieNilpotentEqLebesgueStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HaarLieNilpotentEqLebesgueStatement.lean#L7-L8

import Mathlib
import Definitions.hex_53.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarLieNilpotentEqLebesgue
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_78.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarLieNilpotentEqLebesgueStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.haar_lie_nilpotent_eq_lebesgue : ∀ k r : ℕ, haarLie (Nset k r) 1 = (2 ^ (r * (k + 1) + r * (r - 1)) : ℝ≥0∞) • lebN k r := by sorry
