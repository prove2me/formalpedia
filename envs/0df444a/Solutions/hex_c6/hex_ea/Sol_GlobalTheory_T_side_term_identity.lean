-- Prove2me | solution 1 for GlobalTheory.T.side_term_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:06:02.864534+00:00
-- url     : https://prove2.me/submissions/c300cd7d-154b-435a-aec6-c9175e263bee

import Mathlib
import Definitions.hex_7c.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SideTermIdentity
import Definitions.hex_f0.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_MirabolicGenerators_SideUnfold
import Definitions.hex_ff.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SideTermIdentityStatement
import Theorems.hex_97.hex_df.Thm_GlobalTheory_CompanionTheory_MirSides_sideOf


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
namespace _root_.GlobalTheory.T
theorem _root_.solution : StdGood → BdetLaw → SideOf := by
  first | exact @GlobalTheory.CompanionTheory.MirSides.sideOf | exact GlobalTheory.CompanionTheory.MirSides.sideOf | (intros; apply GlobalTheory.CompanionTheory.MirSides.sideOf <;> assumption)
end _root_.GlobalTheory.T
