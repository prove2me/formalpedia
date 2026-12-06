-- Prove2me | Theorems.hex_3a.hex_39.Thm_PositivityTheory_RgFd_fdAll_of_key
-- name    : PositivityTheory.RgFd.fdAll_of_key
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:41:50.283398+00:00
-- url     : https://prove2.me/theorems/3a39b363-2d05-57b0-b8ee-b10f3d383ad9
-- title:
--   Rg Fd: fd All of key
-- statement:
--   The Rg Fd construction uses the fd All of key property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/FormalDegree/FormalDegreeHilbert/ExplicitFunctionSquareIntegrable.lean#L13-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/FormalDegree/FormalDegreeHilbert/ExplicitFunctionSquareIntegrable.lean#L13-L13

import Definitions.hex_63.hex_40.Def_Development_WeilBound_RepresentationTheoryGL_FormalDegree_FormalDegreeHilbert_NormIndOfSteps
import Definitions.hex_08.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormInductionOfEstimates
import Definitions.hex_8a.hex_39.Def_Development_WeilBound_RepresentationTheoryGL_FormalDegree_FormalDegreeHilbert_FormalDegreeFormula_CoefPow
import Definitions.hex_06.hex_ee.Def_Development_WeilBound_RepresentationTheoryGL_FormalDegree_FormalDegreeHilbert_ExplicitFunctionSquareIntegrable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.RgFd
open PositivityTheory.RgDs

theorem PositivityTheory.RgFd.fdAll_of_key (hK : Key) (hH : Hilb) : FdAll := by sorry
