-- Prove2me | solution 1 for UpperTheory.Cb.isOpenImmersion_inclusion_of_piecewise
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:50:18.856314+00:00
-- url     : https://prove2.me/submissions/4e8659ad-6dee-4b8c-9be0-463dea3c5aa0

import Mathlib
import Definitions.hex_5d.hex_74.Def_Development_EtaleCohomology_EtaleSheaves_LeafInclPiecePf
import Definitions.hex_92.hex_6c.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_LimitOfCofilteredAffineBaseChangeSquares
import Definitions.hex_28.hex_f5.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_LimitCompactOfCofilteredCartesianAffineTransitio
import Definitions.hex_50.hex_f2.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_IsOpenImmersionInclusionOfPiecewise
import Theorems.hex_b3.hex_b5.Thm_UpperTheory_Cb_StagedBaseChange_idx_directed
import Theorems.hex_40.hex_88.Thm_UpperTheory_Cb_StagedBaseChange_lvl_isPullback
import Theorems.hex_a1.hex_a3.Thm_UpperTheory_Cb_StagedBaseChange_stageC_isLimit
import Theorems.hex_c2.hex_10.Thm_UpperTheory_Cb_StagedBaseChange_descMap_isPullback
import Theorems.hex_ec.hex_f5.Thm_UpperTheory_Cb_StagedBaseChange_stageA_comp
import Theorems.hex_fe.hex_22.Thm_UpperTheory_Cb_StagedBaseChange_bcLift_fst
import Theorems.hex_5c.hex_3a.Thm_UpperTheory_Cb_StagedBaseChange_bcLift_snd
import Theorems.hex_e7.hex_7b.Thm_UpperTheory_Cb_StagedBaseChange_fp_stage
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_87.hex_09.Thm_LateralTheory_E_LeafInclPiecePf_bcLift_lvl
import Theorems.hex_7f.hex_9a.Thm_LateralTheory_E_LeafObjGluePf_fp_snd
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
import Theorems.hex_b2.hex_ed.Thm_UpperTheory_limit_compact_of_cofiltered_cartesian_affine_transition
import Theorems.hex_aa.hex_2c.Thm_UpperTheory_limit_of_cofiltered_affine_base_change_squares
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
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 LateralTheory.E.LeafDescendVCut LateralTheory.E.LeafDescendFPPf
  LateralTheory.E.LeafObjFPPf LateralTheory.E.LeafObjGluePf LateralTheory.E.LeafInclDescendPf LateralTheory.E.LeafInclPiecePf
open UpperTheory.Cb.StagedBaseChange
namespace UpperTheory.Cb
theorem _root_.solution : LateralTheory.E.LeafInclPiecePf.LeafInclOpen := by
  intro k _ Ω _ _ X f hf U W hWU R hR DU DW qU qW vU vW hqU hqW hU hW R1 h1 hR1 ψ hψ hc
  haveI := idx_directed R1
  haveI : Nonempty (Idx R1) := ⟨⟨R1, le_rfl, hR1⟩⟩
  haveI : IsFiltered (Idx R1) := inferInstance
  haveI : IsCofiltered (Idx R1)ᵒᵖ := inferInstance
  let i0 : (Idx R1)ᵒᵖ := op ⟨R1, le_rfl, hR1⟩
  obtain ⟨hcZ⟩ := stageC_isLimit h1 hR1 hW
  obtain ⟨hcY⟩ := stageC_isLimit h1 hR1 hU
  have hZ : ∀ {i j : (Idx R1)ᵒᵖ} (e : i ⟶ j), IsPullback ((stageD h1 qW).map e) ((stageP h1 qW).app i)
      ((stageP h1 qW).app j) ((baseD R1).map e) := fun {i j} e =>
    lvl_isPullback (h1.trans j.unop.2.1) (h1.trans i.unop.2.1) (leOfHom e.unop) qW
  have hY : ∀ {i j : (Idx R1)ᵒᵖ} (e : i ⟶ j), IsPullback ((stageD h1 qU).map e) ((stageP h1 qU).app i)
      ((stageP h1 qU).app j) ((baseD R1).map e) := fun {i j} e =>
    lvl_isPullback (h1.trans j.unop.2.1) (h1.trans i.unop.2.1) (leOfHom e.unop) qU
  have sZ : ∀ i : (Idx R1)ᵒᵖ, FP ((stageP h1 qW).app i) := fun i => fp_snd _ _ hqW
  have sY : ∀ i : (Idx R1)ᵒᵖ, FP ((stageP h1 qU).app i) := fun i => fp_snd _ _ hqU
  have cZ := fun i => (fp_stage _ (sZ i)).1
  have qZ := fun i => (fp_stage _ (sZ i)).2
  have cY := fun i => (fp_stage _ (sY i)).1
  have qY := fun i => (fp_stage _ (sY i)).2
  have hm : ∀ i, (stageC h1 hW.w).π.app i ≫ (stageA h1 qU qW ψ hψ).app i =
      X.homOfLE hWU ≫ (stageC h1 hU.w).π.app i := by
    intro i
    change bcLift _ hW.w ≫ descMap h1 _ i.unop.2.1 qU qW ψ hψ = X.homOfLE hWU ≫ bcLift _ hU.w
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, descMap_fst, bcLift_fst,
        reassoc_of% (bcLift_lvl h1 (h1.trans i.unop.2.1) i.unop.2.1 hW.w), reassoc_of% hc, bcLift_fst]
    · rw [Category.assoc, Category.assoc, descMap_snd, bcLift_snd, bcLift_snd]
      simp only [Category.assoc, Scheme.homOfLE_ι_assoc]
  haveI : IsOpenImmersion (X.homOfLE hWU) := by
    haveI : IsOpenImmersion (X.homOfLE hWU ≫ U.ι) := by
      rw [Scheme.homOfLE_ι]
      infer_instance
    exact IsOpenImmersion.of_comp _ U.ι
  let m : (stageC h1 hW.w).pt ⟶ (stageC h1 hU.w).pt := X.homOfLE hWU
  haveI hmo : IsOpenImmersion m := ‹IsOpenImmersion (X.homOfLE hWU)›
  obtain ⟨j, e, V, hV, hα, hπ⟩ := UpperTheory.limit_of_cofiltered_affine_base_change_squares _ (baseD R1) (stageD h1 qW) (stageD h1 qU) (stageA h1 qU qW ψ hψ)
    (stageP h1 qW) (stageP h1 qU) (stageA_comp h1 qU qW ψ hψ) hZ hY _ hcZ _ hcY cZ qZ cY qY i0 m hm
  obtain ⟨l, e2, hl⟩ := UpperTheory.limit_compact_of_cofiltered_cartesian_affine_transition _ (baseD R1) (stageD h1 qW) (stageD h1 qU) (stageA h1 qU qW ψ hψ)
    (stageP h1 qW) (stageP h1 qU) (stageA_comp h1 qU qW ψ hψ) hZ hY _ hcZ _ hcY cZ qZ cY qY i0 (sZ i0).1
    (by haveI := (sY i0).1; infer_instance) m hm j e V hV hα hπ
  refine ⟨l.unop.1, l.unop.2.1, l.unop.2.2, fun R'' h h1' hle => ?_⟩
  exact MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (descMap_isPullback h1 qU qW ψ hψ (h1.trans l.unop.2.1) h l.unop.2.1 h1' hle) hl
end UpperTheory.Cb
