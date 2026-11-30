-- Prove2me | solution 1 for Formalism.MainNotions.G.GLWeightTheory.sizes_bound_of_log_estimates
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:40:18.668834+00:00
-- url     : https://prove2.me/submissions/ce439a3e-152e-45df-a453-2d945efb89bb

import Definitions.hex_0a.hex_a3.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_InvariantProjectionExtremalFormula
import Definitions.hex_12.hex_b1.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightConditionFromIntegralForm
import Definitions.hex_f1.hex_59.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_FiltrationAdjointStable
import Theorems.hex_a7.hex_d2.Thm_Formalism_MainNotions_G_GLWeightTheory_extremal_projector_preserves_weight
import Theorems.hex_42.hex_f5.Thm_Formalism_MainNotions_G_GLWeightTheory_extremal_projector_fixes_hwv
import Theorems.hex_ab.hex_b0.Thm_Formalism_MainNotions_G_GLWeightTheory_extremal_projector_sub_mem_nMinus
import Theorems.hex_4b.hex_68.Thm_Formalism_MainNotions_G_GLWeightTheory_simple_raising_kill_all_raising
import Theorems.hex_79.hex_20.Thm_Formalism_MainNotions_G_GLWeightTheory_hwv_mem_nMinus_eq_zero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


section
noncomputable section
open Finset
namespace Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
section
variable {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
end
private theorem operatorsShiftWeightsByRoots_of_isGLRep {n : ℕ} {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (E : GLOps n K V) (hE : IsGLRep E) : OperatorsShiftWeightsByRoots E := by
  have h1y : ∀ y : V, (1 : Module.End K V) y = y := fun _ => rfl
  intro a b ν x hx
  simp only [weightSp, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
    LinearMap.smul_apply, h1y, sub_eq_zero] at hx ⊢
  intro c
  have claim : ((if c = a then E c b else 0) - (if b = c then E a c else 0)) x =
      ((rootW a b c : ℤ) : K) • E a b x := by
    by_cases h1 : c = a <;> by_cases h2 : b = c
    · subst h1; subst h2; simp [rootW]
    · subst h1; simp [rootW, h2, Ne.symm h2]
    · subst h2; simp [rootW, h1]
    · simp [rootW, h1, h2, Ne.symm h1, Ne.symm h2]
  have hc : E c c (E a b x) - E a b (E c c x) =
      ((if c = a then E c b else 0) - (if b = c then E a c else 0)) x :=
    LinearMap.congr_fun (hE.1 c c a b) x
  rw [hx c, map_smul, claim, sub_eq_iff_eq_add] at hc
  rw [hc, Pi.add_apply, Int.cast_add, add_smul]
  exact add_comm _ _
end Formalism.MainNotions.G.GLWeightTheory
end
end

set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
namespace Formalism.MainNotions.G.GLWeightTheory
theorem _root_.solution (D : Formalism.BasicNotions.D7) (h : SimpleRaisingKillsExtremalProjector) : adm5 D := by
  intro K V _ _ _ _ _ n E hE mu hmu ord hord T hT
  have hs : OperatorsShiftWeightsByRoots E := operatorsShiftWeightsByRoots_of_isGLRep E hE
  have hlt : ∀ ab ∈ ord, ab.1 < ab.2 := by
    unfold NormalOrder at hord
    exact hord.2.1
  have hwt : ∀ x ∈ weightSp E mu, pp E mu ord T x ∈ weightSp E mu :=
    fun x hx => extremal_projector_preserves_weight hs mu mu ord T x hx
  refine ⟨hwt, ?_, ?_⟩
  · intro x hx hn
    have hsimple : ∀ a b : Fin n, a.val + 1 = b.val → E a b (pp E mu ord T x) = 0 :=
      h K V n E hE mu hmu ord hord T hT x hx
    have hall : ∀ a b : Fin n, a < b → E a b (pp E mu ord T x) = 0 := by
      intro a b hab
      have hab' : a.val < b.val := hab
      exact simple_raising_kill_all_raising hE _ hsimple (b.val - a.val - 1) a b (by omega)
    have hyn : pp E mu ord T x ∈ nMinus E := by
      have h2 := Submodule.add_mem _ (extremal_projector_sub_mem_nMinus E mu ord T x hlt) hn
      rwa [sub_add_cancel] at h2
    exact hwv_mem_nMinus_eq_zero D E hE mu _ (hwt x hx) hall hyn
  · intro x hx hr
    exact extremal_projector_fixes_hwv E mu ord T x (fun ab hab => hr ab.1 ab.2 (hlt ab hab))
end Formalism.MainNotions.G.GLWeightTheory
