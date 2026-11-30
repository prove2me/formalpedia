-- Prove2me | solution 1 for PI.TransInvLatW.transInvLat_main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:35:28.710136+00:00
-- url     : https://prove2.me/submissions/4957b690-be86-455a-83ef-a3fd7091f0c4

import Definitions.hex_70.hex_26.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TranslationInvariantLattice_TransInvLatOfPhase
import Definitions.hex_3f.hex_4b.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_AreaLat
import Definitions.hex_dd.hex_66.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TranslationInvariantLattice_TransInvLatMain
import Theorems.hex_3c.hex_d0.Thm_PI_TransInvLatW_phaseOne
import Theorems.hex_06.hex_0a.Thm_PI_TransInvLatW_transInvLat_of_phase


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Classical Complex
open PI PI.TransInvLatW
namespace PI.TransInvLatW
theorem _root_.solution : PI.TransInvLat := transInvLat_of_phase phaseOne
end PI.TransInvLatW
