-- Prove2me | solution 2 for PositivityTheory.jumpWindows.hecke_operator_of_automorphic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:18:49.080096+00:00
-- url     : https://prove2.me/submissions/6fabe4a6-9232-4b46-9661-d90975ab7ad8

import Definitions.hex_67.hex_f9.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_WhittakerVanishingImpliesZero
import Definitions.hex_7d.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeEigenfunctionsClosed
import Definitions.hex_38.hex_1b.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_HeckeOperatorOfAutomorphic
import Theorems.hex_c6.hex_a8.Thm_GlobalTheory_CompanionTheory_HeckeEigenspaces_hecke_eigenfunctions_closed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.jumpWindows
namespace PositivityTheory.jumpWindows
theorem _root_.solution : G0 → G2c :=
  GlobalTheory.CompanionTheory.HeckeEigenspaces.hecke_eigenfunctions_closed
end PositivityTheory.jumpWindows
