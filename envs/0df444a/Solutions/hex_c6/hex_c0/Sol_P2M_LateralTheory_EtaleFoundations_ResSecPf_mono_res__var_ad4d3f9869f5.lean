-- Prove2me | solution 1 for P2M_LateralTheory_EtaleFoundations_ResSecPf_mono_res__var_ad4d3f9869f5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:55:56.874372+00:00
-- url     : https://prove2.me/submissions/12570316-1b5e-4bba-b37f-6ccb926a385b

import Definitions.hex_d5.hex_0e.Def_Development_EtaleCohomology_TateTwists_EtaleInjectiveResolutionSectionsLocallyExact
import Definitions.hex_6c.hex_2f.Def_Development_EtaleCohomology_TateTwists_EtaleSheafInjectiveResolutionInitialShortComplex
import Theorems.hex_0b.hex_c1.Thm_P2M_LateralTheory_EtaleFoundations_ResSecPf_res__e_dc0d6c2f2d8c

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
theorem _root_.solution (F : Shv R) : Mono (resι R F) := by
  have : Mono ((injectiveResolution F).ι.f 0) := inferInstance
  have h := resι_e R F
  have : Mono (resι R F ≫ ((injectiveResolution F).cochainComplexXIso 0 0 rfl).hom) := by
    rw [h]; assumption
  exact mono_of_mono _ ((injectiveResolution F).cochainComplexXIso 0 0 rfl).hom
end LateralTheory.EtaleFoundations.ResSecPf
