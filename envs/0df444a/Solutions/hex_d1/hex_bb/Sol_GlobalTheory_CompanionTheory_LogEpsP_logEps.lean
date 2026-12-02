-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LogEpsP.logEps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T12:08:38.029161+00:00
-- url     : https://prove2.me/submissions/3c0a9dc5-cdab-4fd3-8c8a-643df3917e87

import Mathlib
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_c5.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AcrisZeroImageDividedPower
import Theorems.hex_c8.hex_ce.Thm_GlobalTheory_CompanionTheory_LogEpsP_cris_log
import Theorems.hex_ee.hex_70.Thm_GlobalTheory_CompanionTheory_LogEpsP_cris_logTerm
import Theorems.hex_26.hex_5c.Thm_GlobalTheory_CompanionTheory_LogEpsP_acrisZero_image_divided_power
import Theorems.hex_17.hex_0d.Thm_GlobalTheory_CompanionTheory_LogEpsP_map_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry Opposite GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
noncomputable section
namespace GlobalTheory.CompanionTheory.LogEpsP
theorem _root_.solution : CrystallineSemistableComparison.E.LogEps := by
  intro l _ A n
  refine ⟨fun k => A.cris0 (ACris.dpowZero (ACris.mu_mem_ker (untilt_epsilon (p := l))) k), fun k => ?_, ?_⟩
  · rw [GlobalTheory.CompanionTheory.LogEpsP.acrisZero_image_divided_power, GlobalTheory.CompanionTheory.LogEpsP.map_mu]
  · rw [ACris.periodT, GlobalTheory.CompanionTheory.LogEpsP.cris_log]
    exact Finset.sum_congr rfl fun k _ => GlobalTheory.CompanionTheory.LogEpsP.cris_logTerm A n k _
end GlobalTheory.CompanionTheory.LogEpsP
