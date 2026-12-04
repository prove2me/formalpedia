-- Prove2me | solution 1 for GlobalTheory.T.euclidean_total
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T20:30:11.955519+00:00
-- url     : https://prove2.me/submissions/31d6a065-fc6e-4f44-94b2-e781051b4e1a

import Mathlib
import Definitions.hex_86.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EuclideanTotal
import Mathlib
import Definitions.hex_c7.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FockTranslateSchwartzMajorant
import Definitions.hex_94.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EuclideanTotalStatement
import Theorems.hex_0a.hex_c1.Thm_GlobalTheory_CompanionTheory_ThTot_EucT_eucTotal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.ThTot
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : EucTotal := by
  first | exact @GlobalTheory.CompanionTheory.ThTot.EucT.eucTotal | exact GlobalTheory.CompanionTheory.ThTot.EucT.eucTotal | (intros; apply GlobalTheory.CompanionTheory.ThTot.EucT.eucTotal <;> assumption)
end _root_.GlobalTheory.T
