-- Prove2me | solution 1 for PositivityTheory.jumpWindows.hecke_operator_of_automorphic
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T07:02:40.9211+00:00
-- url     : https://prove2.me/submissions/195ea3bf-85db-4487-afd1-f9bd8fc615e4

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
theorem solution : G0 → G2c := by
  exact GlobalTheory.CompanionTheory.HeckeEigenspaces.hecke_eigenfunctions_closed
