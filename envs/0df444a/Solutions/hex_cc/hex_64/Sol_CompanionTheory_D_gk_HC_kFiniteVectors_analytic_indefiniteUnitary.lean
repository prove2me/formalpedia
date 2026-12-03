-- Prove2me | solution 1 for CompanionTheory.D.gk.HC.kFiniteVectors_analytic_indefiniteUnitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:46:05.215176+00:00
-- url     : https://prove2.me/submissions/1d805c80-d3e4-4cc7-b550-004e5f474c16

import Definitions.hex_b9.hex_e2.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_CasimirRealScalar
import Definitions.hex_81.hex_09.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_CommutatorAdjointHolds
import Definitions.hex_f6.hex_6a.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_SymmetricPowerMatrix
import Theorems.hex_93.hex_8e.Thm_CompanionTheory_D_gk_HC_kFiniteWordBound_indefUnitary
import Theorems.hex_08.hex_fc.Thm_CompanionTheory_D_gk_HC_K_finite_smooth_vectors
import Theorems.hex_73.hex_18.Thm_CompanionTheory_D_gk_HC_kFiniteAnalytic_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.HC
namespace CompanionTheory.D.gk.HC
theorem _root_.solution : GlobalTheory.Published.KFiniteAnalyticUJ := kFiniteAnalytic_of K_finite_smooth_vectors kFiniteWordBound_indefUnitary
end CompanionTheory.D.gk.HC
