-- Prove2me | Theorems.hex_00.hex_aa.Thm_GlobalTheory_CompanionTheory_EisSec_jSec_of_top
-- name    : GlobalTheory.CompanionTheory.EisSec.jSec_of_top
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T20:25:17.282658+00:00
-- url     : https://prove2.me/theorems/00aa248d-9b22-5019-a020-c0545b0c8c18
-- title:
--   Eis Sec: j Sec of top
-- statement:
--   The Eis Sec construction uses the j Sec of top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TriangularLowerRightDiag.lean#L378-L378
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TriangularLowerRightDiag.lean#L378-L378

import Definitions.hex_f5.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SiegelOneDescent_Descend2
import Definitions.hex_57.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TriangularLowerRightDiag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField
open scoped NumberField.AdeleRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisSec
open PositivityTheory.RgEis PositivityTheory.RgEis.So GroundTheory.Global

theorem GlobalTheory.CompanionTheory.EisSec.jSec_of_top : JTop → JSec := by sorry
