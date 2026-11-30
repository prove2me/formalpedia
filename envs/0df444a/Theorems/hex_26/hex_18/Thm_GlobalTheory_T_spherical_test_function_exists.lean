-- Prove2me | Theorems.hex_26.hex_18.Thm_GlobalTheory_T_spherical_test_function_exists
-- name    : GlobalTheory.T.spherical_test_function_exists
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T22:04:20.904817+00:00
-- url     : https://prove2.me/theorems/261868d4-43a9-5a3a-a474-a5f8e3334874
-- title:
--   T: spherical test function exists
-- statement:
--   The T construction uses the spherical test function exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SphericalTestFunctionExistsStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SphericalTestFunctionExistsStatement.lean#L5-L6

import Mathlib
import Definitions.hex_ef.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SphericalTestFunctionExists
import Definitions.hex_86.hex_dc.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_IsEpCont
import Definitions.hex_e5.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SphericalTestFunctionExistsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.spherical_test_function_exists : PositivityTheory.RgEis.TestSph := by sorry
