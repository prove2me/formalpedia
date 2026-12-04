-- Prove2me | solution 1 for GlobalTheory.T.right_identity_statement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T16:23:41.384196+00:00
-- url     : https://prove2.me/submissions/4097617a-6738-46dc-a91b-e2b07febe7c1

import Mathlib
import Definitions.hex_8a.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RightIdentityStatement
import Definitions.hex_a6.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_HeckeEta
import Definitions.hex_da.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RightIdentityStatementStatement
import Theorems.hex_7d.hex_74.Thm_GlobalTheory_CompanionTheory_Dblock_rightId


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
namespace _root_.GlobalTheory.T
theorem _root_.solution : RightId := by
  first | exact @GlobalTheory.CompanionTheory.Dblock.rightId | exact GlobalTheory.CompanionTheory.Dblock.rightId | (intros; apply GlobalTheory.CompanionTheory.Dblock.rightId <;> assumption)
end _root_.GlobalTheory.T
