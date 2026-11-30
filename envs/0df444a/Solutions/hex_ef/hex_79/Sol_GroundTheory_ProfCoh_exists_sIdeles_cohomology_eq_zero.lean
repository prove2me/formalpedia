-- Prove2me | solution 1 for GroundTheory.ProfCoh.exists_sIdeles_cohomology_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:36:40.464127+00:00
-- url     : https://prove2.me/submissions/f66c9149-d43f-4aee-a917-e2ac35bd79a6

import Mathlib
import Definitions.hex_f2.hex_11.Def_GroundTheory_GlobalFields_IdeleGroups_SIdeleGroups_Galois
import Definitions.hex_82.hex_5c.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Action
import Definitions.hex_74.hex_30.Def_GroundTheory_ProfiniteCohomology_ColimitUnion
import Definitions.hex_32.hex_f8.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleCohomology_ExistsSIdelesCohomologyEqZero
import Theorems.hex_2a.hex_81.Thm_GroundTheory_ProfCoh_exists_mem_sIdelesSubmodule
import Theorems.hex_19.hex_b5.Thm_GroundTheory_ProfCoh_exists_cohomologyMap_subrepInclusion_eq_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory IsDedekindDomain NumberField GroundTheory.Global GroundTheory.Global.IdeleGroup
  GroundTheory.Global.AdeleBaseChange
variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
variable [IsGalois K L]
namespace GroundTheory.ProfCoh
theorem _root_.solution (n : ℕ) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (y : cohomology ((ideleRep K L).subrepresentation (sIdelesSubmodule K L S)
      (sIdelesSubmodule_stable K L S)) n)
    (hy : (cohomologyMap (Rep.subtype (ideleRep K L) (sIdelesSubmodule K L S)
      (sIdelesSubmodule_stable K L S)) n).hom y = 0) :
    ∃ (T : Finset (HeightOneSpectrum (𝓞 K))) (h : S ≤ T),
      (cohomologyMap (subrepInclusion (ideleRep K L) (sIdelesSubmodule K L)
        (sIdelesSubmodule_mono K L) (sIdelesSubmodule_stable K L) h) n).hom y = 0 :=
  exists_cohomologyMap_subrepInclusion_eq_zero (ideleRep K L) (sIdelesSubmodule K L)
    (sIdelesSubmodule_mono K L) (sIdelesSubmodule_stable K L) (exists_mem_sIdelesSubmodule K L) n
    S y hy
end GroundTheory.ProfCoh
