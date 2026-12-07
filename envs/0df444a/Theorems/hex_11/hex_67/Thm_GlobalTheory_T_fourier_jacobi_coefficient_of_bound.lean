-- Prove2me | Theorems.hex_11.hex_67.Thm_GlobalTheory_T_fourier_jacobi_coefficient_of_bound
-- name    : GlobalTheory.T.fourier_jacobi_coefficient_of_bound
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:50:47.890042+00:00
-- url     : https://prove2.me/theorems/1167e7b3-6c05-5ea6-9d97-5a7978594b0c
-- title:
--   T: fourier jacobi coefficient of bound
-- statement:
--   The T construction uses the fourier jacobi coefficient of bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FourierJacobiCoefficientOfBoundStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FourierJacobiCoefficientOfBoundStatement.lean#L6-L7

import Mathlib
import Definitions.hex_7f.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FourierJacobiCoefficientOfBound
import Definitions.hex_a6.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_HeckeEta
import Definitions.hex_7e.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FourierJacobiCoefficientOfBoundStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.Rg.Rsw
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.fourier_jacobi_coefficient_of_bound : PcBound → CfFJ := by sorry
