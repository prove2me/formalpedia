-- Prove2me | solution 1 for GlobalTheory.FiltrationEquivalenceRelation.level_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:57:35.377393+00:00
-- url     : https://prove2.me/submissions/30d066bc-c1cb-4bc7-a9f0-9bd4768f9a77

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_7f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemOrthSucc
import Theorems.hex_9d.hex_00.Thm_GlobalTheory_FiltrationEquivalenceRelation_eig_bound
import Theorems.hex_ac.hex_e2.Thm_GlobalTheory_FiltrationEquivalenceRelation_exists_pr
import Theorems.hex_36.hex_43.Thm_GlobalTheory_FiltrationEquivalenceRelation_KSt_orth
import Theorems.hex_db.hex_df.Thm_GlobalTheory_FiltrationEquivalenceRelation_KSt_inf
import Theorems.hex_5a.hex_75.Thm_GlobalTheory_FiltrationEquivalenceRelation_exists_hw
import Theorems.hex_e3.hex_f2.Thm_GlobalTheory_FiltrationEquivalenceRelation_Rep_CK_comm
import Theorems.hex_bd.hex_c6.Thm_GlobalTheory_FiltrationEquivalenceRelation_Fil_fd
import Theorems.hex_1e.hex_cd.Thm_GlobalTheory_FiltrationEquivalenceRelation_Fil_K
import Theorems.hex_30.hex_0f.Thm_GlobalTheory_FiltrationEquivalenceRelation_word_zero
import Theorems.hex_32.hex_64.Thm_GlobalTheory_FiltrationEquivalenceRelation_Ph_norm
import Theorems.hex_15.hex_49.Thm_GlobalTheory_FiltrationEquivalenceRelation_Ph_inv
import Theorems.hex_47.hex_2c.Thm_GlobalTheory_FiltrationEquivalenceRelation_Ph_CK_symm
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



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FiltrationEquivalenceRelation
open Formalism.BasicNotions.TH
open scoped InnerProductSpace
variable {p q : ℕ}
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable {E : Ix p q → Ix p q → Module.End ℂ V} {U : Submodule ℂ V} {π : Module.End ℂ V}
namespace GlobalTheory.FiltrationEquivalenceRelation
theorem _root_.solution (h : Rep E) (hU : KSt E U) [FiniteDimensional ℂ U] (hπ : IsPr π U) {m : ℝ}
    (hb : ∀ ν, ∀ y ∈ Fil E U 2, Hw E ν y → Ph E π 1 y ≠ 0 → m ≤ casK ν) (y : V) :
    m * ‖Ph E π 1 y‖ ^ 2 ≤ (⟪Ph E π 1 y, Ph E π 1 (CK E y)⟫_ℂ).re := by
  haveI := Fil_fd (E := E) (U := U) 2
  have hker : KSt E (LinearMap.ker (Ph E π 1)) := by
    intro a b hab x hx
    rw [LinearMap.mem_ker] at hx ⊢
    rw [← inner_self_eq_zero (𝕜 := ℂ), Ph_inv h hU hπ hab, hx, inner_zero_left]
  set R := Fil E U 2 ⊓ LinearMap.ker (Ph E π 1) with hR
  have hRK : KSt E R := (Fil_K h hU 2).inf hker
  haveI : FiniteDimensional ℂ R := Submodule.finiteDimensional_of_le inf_le_left
  set S := Fil E U 2 ⊓ Rᗮ with hS
  have hSK : KSt E S := (Fil_K h hU 2).inf (hRK.orth h)
  haveI : FiniteDimensional ℂ S := Submodule.finiteDimensional_of_le inf_le_left
  have hdef : ∀ x ∈ S, Ph E π 1 x = 0 → x = 0 := fun x hx h0 => by
    have := (Submodule.mem_orthogonal _ _).mp hx.2 x ⟨hx.1, h0⟩
    rwa [inner_self_eq_zero] at this
  have key := eig_bound (Ph E π 1) (CK E) m (Ph_CK_symm h hU hπ 1) _ S inferInstance rfl
    (fun x hx => hSK.CK hx) hdef (fun t v hv hv0 hCv => by
      haveI : FiniteDimensional ℂ ↥(S ⊓ (CK E).eigenspace t) :=
        Submodule.finiteDimensional_of_le inf_le_left
      obtain ⟨ν, z, hz, hz0, hzw⟩ := exists_hw h (S ⊓ (CK E).eigenspace t)
        (fun h => hv0 (by
          have : v ∈ S ⊓ (CK E).eigenspace t := ⟨hv, Module.End.mem_eigenspace_iff.mpr hCv⟩
          rwa [h, Submodule.mem_bot] at this))
        (hSK.inf fun a b hab x hx => by
          rw [Module.End.mem_eigenspace_iff] at hx ⊢
          rw [← h.CK_comm hab, hx, map_smul])
      have e := Module.End.mem_eigenspace_iff.mp hz.2
      rw [hzw.CK h] at e
      rw [← smul_left_injective ℂ hz0 e]
      exact hb ν z hz.1.1 hzw fun h0 => hz0 (hdef z hz.1 h0))
  obtain ⟨π2, hπ2⟩ := exists_pr (Fil E U 2)
  obtain ⟨ρ, hρ⟩ := exists_pr R
  have h1 : π2 y - ρ (π2 y) ∈ S := ⟨Submodule.sub_mem _ (hπ2.1 y) (hρ.1 _).1, hρ.2 _⟩
  have h2 : y - (π2 y - ρ (π2 y)) ∈ LinearMap.ker (Ph E π 1) := by
    have e : y - (π2 y - ρ (π2 y)) = (y - π2 y) + ρ (π2 y) := by abel
    rw [e]
    refine Submodule.add_mem _ ?_ (hρ.1 _).2
    rw [LinearMap.mem_ker, ← norm_eq_zero, ← pow_eq_zero_iff (two_ne_zero), Ph_norm]
    exact Finset.sum_eq_zero fun w _ => by rw [word_zero h hπ 1 w _ (hπ2.2 y)]; simp
  have h3 := hker.CK h2
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at h2
  rw [LinearMap.mem_ker, map_sub, map_sub, sub_eq_zero] at h3
  rw [h2, h3]
  exact key _ h1
end GlobalTheory.FiltrationEquivalenceRelation
