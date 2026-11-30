-- Prove2me | solution 1 for PI.RootUnitModP.W.rootOfUnity_eq_one_mod_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:18:42.039718+00:00
-- url     : https://prove2.me/submissions/78173035-cfe0-4a1c-9eb7-c536291afcde

import Mathlib
import Definitions.hex_0a.hex_fe.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_IdCell
import Definitions.hex_8a.hex_f1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RootsOfUnityModPrime_RootUnitModPMain
import Theorems.hex_cf.hex_da.Thm_PI_RootUnitModP_W_root_eq_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.RootUnitModP PI.RootUnitModP.W
open NumberField IsDedekindDomain
namespace PI.RootUnitModP.W
theorem _root_.solution (E : Type) [Field E] [NumberField E] : Formalism.L2.SG.IdCell.RootModP E := by
  intro g P ζ hg hg3 hgP hgP2 hroot hζP
  obtain ⟨n, hn, hζn⟩ := hroot
  exact root_eq_one P.asIdeal P.isPrime g hg hg3 hgP hgP2 ζ n hn hζn hζP
end PI.RootUnitModP.W
