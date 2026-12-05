-- Prove2me | solution 1 for GlobalTheory.T.lattice_volume_unramified
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:01:04.778222+00:00
-- url     : https://prove2.me/submissions/1c2fb10f-6cd4-46ca-bc98-c2634fbc0cdf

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
theorem solution : PositivityTheory.SiegelWeilFormula.Gunr.VolLat := by
  first | exact @GlobalTheory.CompanionTheory.GunrVol.volLat | exact GlobalTheory.CompanionTheory.GunrVol.volLat | (intros; apply GlobalTheory.CompanionTheory.GunrVol.volLat <;> assumption)
