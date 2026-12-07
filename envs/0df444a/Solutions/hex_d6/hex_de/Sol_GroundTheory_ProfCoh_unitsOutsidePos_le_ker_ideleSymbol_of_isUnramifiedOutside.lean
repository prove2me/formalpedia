-- Prove2me | solution 1 for GroundTheory.ProfCoh.unitsOutsidePos_le_ker_ideleSymbol_of_isUnramifiedOutside
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:21:55.330353+00:00
-- url     : https://prove2.me/submissions/8f0cd4f7-0cba-4d1c-bbee-7c2890f89ab5

import Mathlib
import Definitions.hex_9e.hex_c1.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_ClassFieldGSDefs
import Definitions.hex_d1.hex_6a.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_IsUnramifiedOutsideIffLeMaxUnramifiedOutside
import Definitions.hex_63.hex_53.Def_GroundTheory_GlobalFields_ClassFieldConsequences_Conductor
import Definitions.hex_3b.hex_9e.Def_GroundTheory_GlobalFields_ClassFieldConsequences_RayClassField
import Definitions.hex_b4.hex_40.Def_GroundTheory_GlobalFields_KummerTheory_LocalIndexAtPlace
import Definitions.hex_f0.hex_89.Def_GroundTheory_GlobalFields_KummerTheory_Splitting
import Definitions.hex_7a.hex_0d.Def_GroundTheory_GlobalFields_IdeleGroups_LocalConditionIndex
import Definitions.hex_19.hex_c7.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_ClassFieldGSUnram
import Theorems.hex_e3.hex_05.Thm_GroundTheory_ProfCoh_unitsOutsidePos_le_ker_ideleSymbol
import Theorems.hex_6f.hex_ae.Thm_GroundTheory_ProfCoh_ramificationIdx_eq_one_of_isUnramifiedOutside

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
open NumberField IsDedekindDomain GroundTheory.Global GroundTheory.Global.IdeleGroup GroundTheory.Global.SemiLocal Function
noncomputable section
variable {K : Type*} [Field K] [NumberField K] (S : Set (HeightOneSpectrum (𝓞 K)))
variable {Ω : Type*} [Field Ω] [Algebra K Ω]
namespace GroundTheory.ProfCoh
theorem _root_.solution (E : IntermediateField K Ω)
    [FiniteDimensional K E] [IsAbelianGalois K E] (hE : IsUnramifiedOutside S E) :
    unitsOutsidePos S ≤ (ideleSymbol K E).ker :=
  unitsOutsidePos_le_ker_ideleSymbol S E fun _ hv w ↦
    ramificationIdx_eq_one_of_isUnramifiedOutside S hE hv w
end GroundTheory.ProfCoh
