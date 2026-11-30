-- Prove2me | solution 1 for rootUnitModP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:04:40.199906+00:00
-- url     : https://prove2.me/submissions/c93dcb49-6af9-4091-8a66-bfdd61cce52f

import Mathlib
import Definitions.hex_0a.hex_fe.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_IdCell
import Definitions.hex_8a.hex_f1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootsOfUnityModPrime_RootUnitModPMain
import Definitions.hex_20.hex_4a.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_RootUnitModP
import Theorems.hex_d9.hex_08.Thm_PI_RootUnitModP_W_rootOfUnity_eq_one_mod_prime


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem _root_.solution (E : Type) [Field E] [NumberField E] : Formalism.L2.SG.IdCell.RootModP E :=
  PI.RootUnitModP.W.rootOfUnity_eq_one_mod_prime E
