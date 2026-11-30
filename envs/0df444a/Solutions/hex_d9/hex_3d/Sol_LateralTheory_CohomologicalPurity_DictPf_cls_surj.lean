-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.DictPf.cls_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:52:03.202656+00:00
-- url     : https://prove2.me/submissions/e3086fd2-9a93-45e9-bb42-57331e43b40e

import Definitions.hex_a6.hex_fe.Def_Development_EtaleCohomology_CohomologicalPurity_LeafClCut
import Definitions.hex_ac.hex_10.Def_Development_EtaleCohomology_KummerTheory_FlasquePf
import Definitions.hex_30.hex_de.Def_Development_EtaleCohomology_CohomologicalPurity_LeafDictPf
import Theorems.hex_c3.hex_29.Thm_LateralTheory_CohomologicalPurity_DictPf_res_pair
import Theorems.hex_27.hex_c8.Thm_LateralTheory_CohomologicalPurity_DictPf_sres_sub
import Theorems.hex_7a.hex_9b.Thm_LateralTheory_CohomologicalPurity_DictPf_smap_sub
import Theorems.hex_54.hex_93.Thm_LateralTheory_CohomologicalPurity_DictPf_clD_surj
import Theorems.hex_b6.hex_f9.Thm_LateralTheory_CohomologicalPurity_DictPf_clD_ker
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_44.hex_73.Thm_LateralTheory_CohomologicalPurity_Cl_mem_Zc
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.DictPf
variable (hD : Cl.LeafDisc) (hE : LeafEv) (hP : LeafPair) (hB : LeafDbl) (q : ℕ) (n i : ℤ)
include hD hE hP hB
namespace LateralTheory.CohomologicalPurity.DictPf
theorem _root_.solution {X : Scheme.{0}} (U : X.Opens) : Function.Surjective (cls hD hE hP hB q n i U) := by
  intro x
  obtain ⟨m, hm, hmx⟩ := clD_surj hD q n i (Qp U) (pull _ (eD hB U).hom (tw q i) n x.1)
  have h0 : clD hD q n i (yoneda.obj X) ((free _).map (pushout.inr _ _) ≫ m) = 0 := by
    erw [← pull_cl hD q n i (yoneda.obj X) (Qp U) (pushout.inr _ _) m hm]
    rw [hmx, ← pull_comp, eD_r]
    exact x.2
  have hc' : ((free _).map (pushout.inr _ _) ≫ m) ≫ (KK q i).d n (n + 1) = 0 := by
    rw [Category.assoc, hm, comp_zero]
  obtain ⟨b, hb⟩ := (clD_ker hD q n i _ _ hc').1 h0
  have ht : Sec.map ((KK q i).d (n - 1) n) (ev b) = ev ((free _).map (pushout.inr _ _) ≫ m) := by
    rw [← ev_comp, hb]
  have mem : ev ((free _).map (pushout.inl _ _) ≫ m) - ev ((free _).map (pushout.inr _ _) ≫ m) ∈ Cl.Zc (KK q i) U n := by
    refine (Cl.mem_Zc _).2 ⟨by rw [sres_sub, res_pair hE m, sub_self], ?_⟩
    simp only [smap_sub, ← ev_comp, Category.assoc, hm, comp_zero, ev_zero hE, sub_zero]
  let a : Cl.Zc (KK q i) U n := ⟨_, mem⟩
  let N := mk hP U (ev b) (ev b) rfl
  have N_l : ev ((free _).map (pushout.inl _ _) ≫ N) = ev b := mk_l hP U (ev b) (ev b) rfl
  have N_r : ev ((free _).map (pushout.inr _ _) ≫ N) = ev b := mk_r hP U (ev b) (ev b) rfl
  have hM : m = Mz hP q n i U a + N ≫ (KK q i).d (n - 1) n := by
    apply ext_ev hE hP
    · rw [Preadditive.comp_add, (hE _ _ _).2.1, ← Category.assoc ((free _).map (pushout.inl _ _)) N,
        ev_comp ((free _).map (pushout.inl _ _) ≫ N), N_l, ht]
      unfold Mz; rw [mk_l]; exact (sub_add_cancel _ _).symm
    · rw [Preadditive.comp_add, (hE _ _ _).2.1, ← Category.assoc ((free _).map (pushout.inr _ _)) N,
        ev_comp ((free _).map (pushout.inr _ _) ≫ N), N_r, ht]
      unfold Mz; rw [mk_r, zero_add]
  have hNc : (N ≫ (KK q i).d (n - 1) n) ≫ (KK q i).d n (n + 1) = 0 := by
    rw [Category.assoc, HomologicalComplex.d_comp_d, comp_zero]
  have hN : clD hD q n i (Qp U) (N ≫ (KK q i).d (n - 1) n) = 0 := (clD_ker hD q n i _ _ hNc).2 ⟨N, rfl⟩
  refine ⟨a, ?_⟩
  apply Subtype.ext
  show clsV hD hP hB q n i U a = x.1
  unfold clsV
  have key : clD hD q n i (Qp U) (Mz hP q n i U a) = pull _ (eD hB U).hom (tw q i) n x.1 := by
    calc clD hD q n i (Qp U) (Mz hP q n i U a)
        = clD hD q n i (Qp U) (Mz hP q n i U a + N ≫ (KK q i).d (n - 1) n) := by
          rw [clD_add hD q n i _ _ _ (Mz_coc hE hP q n i a) hNc, hN, add_zero]
      _ = clD hD q n i (Qp U) m := by rw [← hM]
      _ = _ := hmx
  rw [key, ← pull_comp, Iso.inv_hom_id, pull_id]
end LateralTheory.CohomologicalPurity.DictPf
