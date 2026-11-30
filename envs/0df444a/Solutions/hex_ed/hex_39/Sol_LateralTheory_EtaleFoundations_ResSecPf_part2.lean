-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.ResSecPf.part2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T21:01:01.71514+00:00
-- url     : https://prove2.me/submissions/e55dbaed-a937-4033-9c6d-e6cab3c84286

import Definitions.hex_d5.hex_0e.Def_Development_EtaleCohomology_TateTwists_EtaleInjectiveResolutionSectionsLocallyExact
import Definitions.hex_6c.hex_2f.Def_Development_EtaleCohomology_TateTwists_EtaleSheafInjectiveResolutionInitialShortComplex
import Theorems.hex_c6.hex_c0.Thm_P2M_LateralTheory_EtaleFoundations_ResSecPf_mono_res__var_ad4d3f9869f5

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.ResSecPf
variable (R : Type) [CommRing R]
namespace LateralTheory.EtaleFoundations.ResSecPf
theorem _root_.solution (F : Shv R) (U : Scheme.{0}) : Function.Injective (Sec.map (resι R F) (U := U)) := by
  have := mono_resι_var R F
  have : Mono ((secF R U).map (resι R F)) := inferInstance
  exact (ModuleCat.mono_iff_injective _).1 this
end LateralTheory.EtaleFoundations.ResSecPf
