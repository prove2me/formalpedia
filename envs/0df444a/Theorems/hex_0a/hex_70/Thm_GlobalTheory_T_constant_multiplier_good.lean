-- Prove2me | Theorems.hex_0a.hex_70.Thm_GlobalTheory_T_constant_multiplier_good
-- name    : GlobalTheory.T.constant_multiplier_good
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:12:47.103641+00:00
-- url     : https://prove2.me/theorems/0a7027b0-1d8c-5440-a845-3127f8dd5cf8
-- title:
--   T: constant multiplier good
-- statement:
--   The T construction uses the constant multiplier good property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConstantMultiplierGoodStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConstantMultiplierGoodStatement.lean#L5-L6

import Mathlib
import Definitions.hex_fd.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantMultiplierGood
import Definitions.hex_a5.hex_f5.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_DictInf
import Definitions.hex_ba.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantMultiplierGoodStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.constant_multiplier_good : PositivityTheory.RgEis.StdGood → PositivityTheory.RgEis.Dict → PositivityTheory.RgEis.DictInf → PositivityTheory.RgEis.CMGood := by sorry
