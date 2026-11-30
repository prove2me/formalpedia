-- Prove2me | Theorems.hex_3f.hex_00.Thm_GlobalTheory_T_side_term_convergence
-- name    : GlobalTheory.T.side_term_convergence
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:27:37.980834+00:00
-- url     : https://prove2.me/theorems/3f00d5c6-0709-43e2-b04b-1ee90f329e89
-- title:
--   T: side term convergence
-- statement:
--   The T construction uses the side term convergence property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SideTermConvergenceStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SideTermConvergenceStatement.lean#L6-L7

import Mathlib
import Definitions.hex_2a.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SideTermConvergence
import Definitions.hex_f0.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_MirabolicGenerators_SideUnfold
import Definitions.hex_66.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SideTermConvergenceStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.RgEis PositivityTheory.RgEis.MG
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.side_term_convergence : EpConv → TestSph → Lines → Term → SideConv := by sorry
