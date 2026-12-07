-- Prove2me | Theorems.hex_25.hex_b9.Thm_GlobalTheory_T_convergence_infimum
-- name    : GlobalTheory.T.convergence_infimum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:22:06.739496+00:00
-- url     : https://prove2.me/theorems/25b95ef6-9d8e-5d98-89df-106694ba5081
-- title:
--   T: convergence infimum
-- statement:
--   The T construction uses the convergence infimum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConvergenceInfimumStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConvergenceInfimumStatement.lean#L7-L8

import Mathlib
import Definitions.hex_c3.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConvergenceInfimum
import Mathlib
import Definitions.hex_e0.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankPosOfLeaves
import Definitions.hex_74.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConvergenceInfimumStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.EGlue
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.convergence_infimum : GlobalTheory.CompanionTheory.EGlue.DiscInf → GlobalTheory.CompanionTheory.EGlue.TopInf → GlobalTheory.CompanionTheory.EGlue.ConvInf := by sorry
