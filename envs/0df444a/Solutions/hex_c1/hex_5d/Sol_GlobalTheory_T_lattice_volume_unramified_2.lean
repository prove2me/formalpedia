-- Prove2me | solution 2 for GlobalTheory.T.lattice_volume_unramified
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:58:35.253195+00:00
-- url     : https://prove2.me/submissions/0d87b1cb-ee06-4713-a9d3-f72d3d973c79

import Mathlib
import Definitions.hex_04.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeVolumeUnramified
import Definitions.hex_a3.hex_d6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_CProps
import Definitions.hex_3c.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeVolumeUnramifiedStatement
import Theorems.hex_84.hex_a4.Thm_GlobalTheory_CompanionTheory_GunrVol_volLat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : PositivityTheory.SiegelWeilFormula.Gunr.VolLat := by
  first | exact @GlobalTheory.CompanionTheory.GunrVol.volLat | exact GlobalTheory.CompanionTheory.GunrVol.volLat | (intros; apply GlobalTheory.CompanionTheory.GunrVol.volLat <;> assumption)
end _root_.GlobalTheory.T
