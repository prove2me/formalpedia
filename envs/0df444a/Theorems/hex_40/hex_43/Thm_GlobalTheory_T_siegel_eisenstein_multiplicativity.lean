-- Prove2me | Theorems.hex_40.hex_43.Thm_GlobalTheory_T_siegel_eisenstein_multiplicativity
-- name    : GlobalTheory.T.siegel_eisenstein_multiplicativity
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:10:55.064741+00:00
-- url     : https://prove2.me/theorems/404329cd-afbf-56d2-b961-fa593f47168f
-- title:
--   T: siegel eisenstein multiplicativity
-- statement:
--   The T construction uses the siegel eisenstein multiplicativity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SiegelEisensteinMultiplicativityStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SiegelEisensteinMultiplicativityStatement.lean#L5-L6

import Mathlib
import Definitions.hex_9b.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelEisensteinMultiplicativity
import Definitions.hex_a5.hex_f5.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_DictInf
import Definitions.hex_20.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelEisensteinMultiplicativityStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.siegel_eisenstein_multiplicativity : PositivityTheory.RgEis.SecLaw → PositivityTheory.RgEis.WallLaw → PositivityTheory.RgEis.Dict → PositivityTheory.RgEis.DictInf → PositivityTheory.RgEis.CMGood → PositivityTheory.RgEis.GrpTop → PositivityTheory.RgEis.BdetLaw → PositivityTheory.RgEis.ExtLaw → PositivityTheory.RgEis.ParLaw → PositivityTheory.RgEis.SgAll → SiegelEisensteinSeries.BRoad.SiegelMult := by sorry
