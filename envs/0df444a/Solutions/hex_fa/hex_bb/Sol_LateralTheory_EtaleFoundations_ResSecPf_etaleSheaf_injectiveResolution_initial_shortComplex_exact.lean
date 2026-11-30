-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.ResSecPf.etaleSheaf_injectiveResolution_initial_shortComplex_exact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:57:08.223339+00:00
-- url     : https://prove2.me/submissions/dd946e5b-8290-4f49-bda8-139fb164cfe6

import Definitions.hex_d5.hex_0e.Def_Development_EtaleCohomology_TateTwists_EtaleInjectiveResolutionSectionsLocallyExact
import Definitions.hex_6c.hex_2f.Def_Development_EtaleCohomology_TateTwists_EtaleSheafInjectiveResolutionInitialShortComplex
import Theorems.hex_0b.hex_c1.Thm_P2M_LateralTheory_EtaleFoundations_ResSecPf_res__e_dc0d6c2f2d8c
import Theorems.hex_92.hex_3b.Thm_P2M_LateralTheory_EtaleFoundations_ResSecPf_d01__0e270bfc70d6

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
theorem _root_.solution (F : Shv R) : (S0 R F).Exact := by
  let I := injectiveResolution F
  have hN : (ShortComplex.mk _ _ I.ι_f_zero_comp_complex_d).Exact :=
    ShortComplex.exact_of_f_is_kernel _ I.isLimitKernelFork
  refine (ShortComplex.exact_iff_of_iso ?_).2 hN
  refine ShortComplex.isoMk (Iso.refl _) (I.cochainComplexXIso 0 0 rfl) (I.cochainComplexXIso 1 1 rfl) ?_ ?_
  · exact (Category.id_comp _).trans (resι_e R F).symm
  · exact d01' R F
end LateralTheory.EtaleFoundations.ResSecPf
