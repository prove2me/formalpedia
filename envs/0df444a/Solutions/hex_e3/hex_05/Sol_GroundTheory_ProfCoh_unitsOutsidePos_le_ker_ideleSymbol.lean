-- Prove2me | solution 1 for GroundTheory.ProfCoh.unitsOutsidePos_le_ker_ideleSymbol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:17:19.952193+00:00
-- url     : https://prove2.me/submissions/f7ea3e0d-ceec-4508-8e8d-f184517f1f57

import Mathlib
import Definitions.hex_9e.hex_c1.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_ClassFieldGSDefs
import Definitions.hex_d1.hex_6a.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_IsUnramifiedOutsideIffLeMaxUnramifiedOutside
import Definitions.hex_63.hex_53.Def_GroundTheory_GlobalFields_ClassFieldConsequences_Conductor
import Definitions.hex_3b.hex_9e.Def_GroundTheory_GlobalFields_ClassFieldConsequences_RayClassField
import Definitions.hex_b4.hex_40.Def_GroundTheory_GlobalFields_KummerTheory_LocalIndexAtPlace
import Definitions.hex_f0.hex_89.Def_GroundTheory_GlobalFields_KummerTheory_Splitting
import Definitions.hex_7a.hex_0d.Def_GroundTheory_GlobalFields_IdeleGroups_LocalConditionIndex
import Definitions.hex_19.hex_c7.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_ClassFieldGSUnram
import Theorems.hex_5f.hex_ec.Thm_GroundTheory_ProfCoh_exponent_conductor_eq_zero
import Theorems.hex_71.hex_61.Thm_GroundTheory_Global_Modulus_congruenceSubgroup_le_ker_ideleSymbol_iff
import Theorems.hex_2a.hex_ed.Thm_GroundTheory_Global_Modulus_mem_congruenceSubgroup
import Theorems.hex_e1.hex_e6.Thm_GroundTheory_ProfCoh_mem_unitsOutside
import Theorems.hex_9e.hex_1c.Thm_GroundTheory_ProfCoh_mem_unitsOutsidePos
import Theorems.hex_1e.hex_71.Thm_P2M_GroundTheory_Global_Modulus_dvd_refl__171ad38dddbd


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
variable (L : Type*) [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
  [IsMulCommutative (L ≃ₐ[K] L)]
namespace GroundTheory.ProfCoh
theorem _root_.solution
    (h : ∀ v ∉ S, ∀ w : PlacesOver L v, w.1.asIdeal.ramificationIdx (𝓞 K) = 1) :
    unitsOutsidePos S ≤ (ideleSymbol K L).ker := by
  refine le_trans (fun x hx ↦ ?_)
    ((Modulus.congruenceSubgroup_le_ker_ideleSymbol_iff (L := L) _).2 (Modulus.dvd_refl' _))
  obtain ⟨hx, hpos⟩ := mem_unitsOutsidePos.1 hx
  obtain ⟨hS, hout⟩ := mem_unitsOutside.1 hx
  refine (Modulus.mem_congruenceSubgroup _).2 ⟨fun v ↦ ?_, fun w _ ↦ hpos w⟩
  by_cases hv : v ∈ S
  · rw [hS v hv]
    exact one_mem _
  · rw [exponent_conductor_eq_zero L (h v hv)]
    exact hout v hv
end GroundTheory.ProfCoh
