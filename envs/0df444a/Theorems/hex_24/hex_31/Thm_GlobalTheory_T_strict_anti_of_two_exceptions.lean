-- Prove2me | Theorems.hex_24.hex_31.Thm_GlobalTheory_T_strict_anti_of_two_exceptions
-- name    : GlobalTheory.T.strict_anti_of_two_exceptions
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:08:53.621284+00:00
-- url     : https://prove2.me/theorems/24319c78-f650-5340-9f18-2e8533a92b57
-- title:
--   T: strict anti of two exceptions
-- statement:
--   The T construction uses the strict anti of two exceptions property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StrictAntiOfTwoExceptionsStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StrictAntiOfTwoExceptionsStatement.lean#L8-L9

import Mathlib
import Definitions.hex_82.hex_00.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StrictAntiOfTwoExceptions
import Definitions.hex_5e.hex_58.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_FineJacquetModules_SegDefs
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_bf.hex_78.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SegmentRepresentation
import Definitions.hex_d3.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StrictAntiOfTwoExceptionsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Seg
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.strict_anti_of_two_exceptions : ∀ (l : ℕ) (hl : 3 ≤ l) (w : Fin l → ℕ) (hw : ∀ a, w a < l) (i j : Fin l) (hi : w i = 0) (hj : w j = l - 1) (h1 : ∀ a b, a < b → a ≠ i → b ≠ i → w b < w a) (h2 : ∀ a b, a < b → a ≠ j → b ≠ j → w b < w a), StrictAnti w := by sorry
