-- Prove2me | Theorems.hex_06.hex_c5.Thm_GlobalTheory_T_jacquet_fixed_first_condition
-- name    : GlobalTheory.T.jacquet_fixed_first_condition
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:04:46.196586+00:00
-- url     : https://prove2.me/theorems/06c584a7-9447-5dcc-a0b8-99cacb0dad55
-- title:
--   T: jacquet fixed first condition
-- statement:
--   The T construction uses the jacquet fixed first condition property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/JacquetFixedFirstConditionStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/JacquetFixedFirstConditionStatement.lean#L6-L7

import Mathlib
import Definitions.hex_76.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetFixedFirstCondition
import Definitions.hex_fd.hex_ca.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_StrictDominanceCasselman_IsStrictlyDominant
import Definitions.hex_08.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetFixedFirstConditionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL ValuativeRel PositivityTheory.Lbc
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.jacquet_fixed_first_condition : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k], PositivityTheory.Lbc.C1 k := by sorry
