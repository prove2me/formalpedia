-- Prove2me | Theorems.hex_3d.hex_dc.Thm_GlobalTheory_T_discrete_infimum
-- name    : GlobalTheory.T.discrete_infimum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T12:19:28.295146+00:00
-- url     : https://prove2.me/theorems/3ddc689d-1205-50f2-887e-f48c68b3a66b
-- title:
--   T: discrete infimum
-- statement:
--   The T construction uses the discrete infimum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DiscreteInfimumStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DiscreteInfimumStatement.lean#L7-L8

import Mathlib
import Definitions.hex_4c.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DiscreteInfimum
import Mathlib
import Definitions.hex_e0.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankPosOfLeaves
import Definitions.hex_64.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DiscreteInfimumStatement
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

theorem GlobalTheory.T.discrete_infimum : GlobalTheory.CompanionTheory.EGlue.DiscInf := by sorry
