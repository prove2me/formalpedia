-- Prove2me | solution 1 for GroundTheory.ProfCoh.exists_isOpen_cohomologyResLE_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T22:01:53.712877+00:00
-- url     : https://prove2.me/submissions/1839aedd-b4b3-4848-bece-8d4773d685dc

import Mathlib
import Definitions.hex_b9.hex_68.Def_GroundTheory_ProfiniteCohomology_InflationRestriction
import Definitions.hex_f9.hex_c9.Def_GroundTheory_ProfiniteCohomology_Factor
import Definitions.hex_00.hex_79.Def_GroundTheory_ProfiniteCohomology_CupProducts_Cocycles
import Definitions.hex_22.hex_eb.Def_GroundTheory_ProfiniteCohomology_ClassFormations_IsIsoCohomologyMapAlongResSubgroupOfHom
import Definitions.hex_9b.hex_bb.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_EqZeroOfCohomologyInflThreeEqZero
import Theorems.hex_ef.hex_07.Thm_GroundTheory_ProfCoh_inv_mul_contractNth_mem
import Theorems.hex_a4.hex_4f.Thm_GroundTheory_ProfCoh_coe_contractNth
import Theorems.hex_55.hex_22.Thm_GroundTheory_GroupCoh_coe_restrictionInv_apply
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_0a.hex_50.Thm_GroundTheory_ProfCoh_ClassFormation_invEquiv_apply
import Theorems.hex_6d.hex_43.Thm_GroundTheory_ProfCoh_QZDual_eval_apply
import Theorems.hex_19.hex_7b.Thm_GroundTheory_ProfCoh_cochainsMapAlong_id
import Theorems.hex_b4.hex_b2.Thm_GroundTheory_ProfCoh_cochainsMapAlong_zero
import Theorems.hex_0b.hex_b0.Thm_GroundTheory_ProfCoh_cocycles_ext
import Theorems.hex_d2.hex_0f.Thm_GroundTheory_ProfCoh_coe_cohomologyResInv_apply
import Theorems.hex_61.hex_67.Thm_GroundTheory_ProfCoh_cohomologyCoindCokernelIso_hom
import Theorems.hex_1f.hex_3e.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_id
import Theorems.hex_7a.hex_0c.Thm_GroundTheory_ProfCoh_cohomologyResLE_eq
import Theorems.hex_ca.hex_fc.Thm_GroundTheory_ProfCoh_exists_openNormalSubgroup_fin_of_isLocallyConstant
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_5a.hex_05.Thm_GroundTheory_ProfCoh_isOpen_stabilizer
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_12.hex_8b.Thm_GroundTheory_ProfCoh_resResHom_hom_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_e6.hex_24.Thm_P2M_GroundTheory_ProfCoh_cochainOf_cocycle__cocyclesMapAlong_ec1d894bd64c
import Theorems.hex_e0.hex_71.Thm_P2M_GroundTheory_ProfCoh_cohomologyMapAlong_cohomology__49daa34c2daa
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.coe_restrictionInv_apply
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.ClassFormation.invEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.QZDual.eval_apply
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_zero
attribute [local simp] GroundTheory.ProfCoh.coe_cohomologyResInv_apply
attribute [local simp] GroundTheory.ProfCoh.cohomologyCoindCokernelIso_hom
attribute [local simp] GroundTheory.ProfCoh.cohomologyMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.resResHom_hom_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory Limits
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] (A : Rep.{u} k G) [IsDiscreteRep A]
namespace GroundTheory.ProfCoh
theorem _root_.solution (N : Subgroup G) (hN : IsClosed (N : Set G)) (n : ℕ)
    (y : cohomology (Rep.res N.subtype A) n) :
    ∃ (H : Subgroup G) (_ : IsOpen (H : Set G)) (hNH : N ≤ H)
      (y' : cohomology (Rep.res H.subtype A) n), (cohomologyResLE A hNH n).hom y' = y := by
  classical
  have : CompactSpace N := isCompact_iff_compactSpace.mp hN.isCompact
  obtain ⟨z, rfl⟩ := cohomologyπ_surjective _ n y
  set c : (Fin n → N) → A := cochainOf _ (cocycleι _ n z) with hc_def
  have hc : IsLocallyConstant c := isLocallyConstant_cochainOf _
  obtain ⟨U, hU⟩ := exists_openNormalSubgroup_fin_of_isLocallyConstant hc
  obtain ⟨O, hO, hOU⟩ := isOpen_induced_iff.1 U.isOpen'
  have hfin : (Set.range c).Finite := hc.range_finite
  set W : Set G := O ∩ ⋂ a ∈ Set.range c, (stabilizer A.ρ a : Set G) with hW
  have hWo : IsOpen W := hO.inter (hfin.isOpen_biInter fun a _ => isOpen_stabilizer A a)
  have hOU' : ∀ m : N, (m : G) ∈ O ↔ m ∈ U := fun m => Set.ext_iff.1 hOU m
  have h1O : (1 : G) ∈ O := by
    have : ((1 : N) : G) ∈ O := (hOU' 1).2 (one_mem U)
    simpa using this
  have h1W : (1 : G) ∈ W := ⟨h1O, Set.mem_iInter₂.2 fun a _ => (stabilizer A.ρ a).one_mem⟩
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hWo h1W
  have hVO : ∀ v ∈ (V : Subgroup G), v ∈ O := fun v hv => (hV hv).1
  have hVfix : ∀ v ∈ (V : Subgroup G), ∀ a ∈ Set.range c, A.ρ v a = a := fun v hv a ha =>
    (Set.mem_iInter₂.1 (hV hv).2 a ha)
  set H : Subgroup G := N ⊔ (V : Subgroup G)
  have hHo : IsOpen (H : Set G) := Subgroup.isOpen_mono le_sup_right V.isOpen'
  have hsel : ∀ h : H, ∃ m : N, ((m : G))⁻¹ * h ∈ (V : Subgroup G) := by
    intro h
    obtain ⟨m, hm, v, hv, hmv⟩ := Subgroup.mem_sup_of_normal_right.1 h.2
    exact ⟨⟨m, hm⟩, by rw [← hmv]; simpa using hv⟩
  choose sel hsel using hsel

  have hP : ∀ (x : Fin n → N) (x' : Fin n → N),
      (∀ i, ((x i : G))⁻¹ * x' i ∈ (V : Subgroup G)) → c x = c x' := by
    intro x x' hxx'
    apply hU
    intro i
    exact (hOU' _).1 (hVO _ (by simpa using hxx' i))
  set c' : (Fin n → H) → A := fun h => c (fun i => sel (h i)) with hc'_def
  have hP' : ∀ (x : Fin n → N) (h : Fin n → H),
      (∀ i, ((x i : G))⁻¹ * (h i : G) ∈ (V : Subgroup G)) → c' h = c x := by
    intro x h hxh
    refine (hP x (fun i => sel (h i)) fun i => ?_).symm
    have := mul_mem (hxh i) (inv_mem (hsel (h i)))
    convert this using 1
    group
  have hc' : IsLocallyConstant c' := by
    rw [IsLocallyConstant.iff_exists_open]
    intro h
    refine ⟨⋂ i, (fun h' : Fin n → H => ((h i : G))⁻¹ * (h' i : G)) ⁻¹' (V : Set G),
      isOpen_iInter_of_finite fun i => V.isOpen'.preimage
        (continuous_const.mul (continuous_subtype_val.comp (continuous_apply i))),
      Set.mem_iInter.2 fun i => by simp, fun h' hh' => ?_⟩
    have hh'' : ∀ i, ((h i : G))⁻¹ * (h' i : G) ∈ (V : Subgroup G) := fun i => Set.mem_iInter.1 hh' i
    refine (hP' (fun i => sel (h i)) h' fun i => ?_).trans rfl
    have := mul_mem (hsel (h i)) (hh'' i)
    convert this using 1
    group
  have t0 : ∀ h : Fin (n + 1) → H, (Rep.res H.subtype A).ρ (h 0) (c' fun i => h i.succ) =
      (Rep.res N.subtype A).ρ (sel (h 0)) (c fun i => sel (h i.succ)) := by
    intro h
    have hv := hsel (h 0)
    change A.ρ (h 0 : G) (c fun i => sel (h i.succ)) = A.ρ (sel (h 0) : G) (c fun i => sel (h i.succ))
    calc A.ρ (h 0 : G) (c fun i => sel (h i.succ))
        = A.ρ ((sel (h 0) : G) * ((sel (h 0) : G)⁻¹ * h 0)) (c fun i => sel (h i.succ)) := by
          rw [mul_inv_cancel_left]
      _ = A.ρ (sel (h 0) : G) (A.ρ ((sel (h 0) : G)⁻¹ * h 0) (c fun i => sel (h i.succ))) := by
          rw [map_mul]
          rfl
      _ = A.ρ (sel (h 0) : G) (c fun i => sel (h i.succ)) := by
          rw [hVfix _ hv _ ⟨_, rfl⟩]
  have tj : ∀ (h : Fin (n + 1) → H) (j : Fin (n + 1)),
      c' (Fin.contractNth j (· * ·) h) = c (Fin.contractNth j (· * ·) fun i => sel (h i)) := by
    intro h j
    refine hP' _ _ fun i => ?_
    rw [coe_contractNth, coe_contractNth]
    exact inv_mul_contractNth_mem (V : Subgroup G) (fun k => (sel (h k) : G)) (fun k => (h k : G))
      (fun k => hsel (h k)) j i
  have hdc : (inhomogeneousCochains.d (Rep.res H.subtype A) n).hom c' = 0 := by
    have hz := d_cocycleι z
    funext h
    have hz' := congrFun hz (fun i => sel (h i))
    rw [inhomogeneousCochains.d_hom_apply] at hz' ⊢
    rw [t0, Finset.sum_congr rfl fun j _ => by rw [tj h j]]
    exact hz'
  let z' : cocycles (Rep.res H.subtype A) n :=
    (cochainsComplex (Rep.res H.subtype A)).cyclesMk (mkCochain _ c' hc') (n + 1) (by simp) (by
      apply cochainOf_injective (A := Rep.res H.subtype A)
      exact (cochainOf_d _).trans hdc)
  have hz' : cochainOf _ (cocycleι _ n z') = c' :=
    congrArg (cochainOf (Rep.res H.subtype A)) ((cochainsComplex (Rep.res H.subtype A)).i_cyclesMk _ _ _ _)
  refine ⟨H, hHo, le_sup_left, cohomologyπ _ n z', ?_⟩
  rw [cohomologyResLE_eq, cohomologyMapAlong_cohomologyπ]
  congr 1
  apply cocycles_ext
  rw [cochainOf_cocycleι_cocyclesMapAlong, hz']
  funext g
  exact hP' g (fun i => Subgroup.inclusion le_sup_left (g i)) fun i => by simp
end GroundTheory.ProfCoh
