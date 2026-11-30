-- Prove2me | solution 1 for SphereOddDegree.smallChainsInclusion_injective_on_homology
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:44:47.103135+00:00
-- url     : https://prove2.me/submissions/69ccd98c-d7e5-40a6-b858-ab99c7ea93c1

import Mathlib
import Definitions.hex_f2.hex_15.Def_NRR_OddSphereDegree_AlgebraicTopology_SmallChainComplex
import Definitions.hex_f4.hex_dd.Def_NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionSmallChains
import Definitions.hex_74.hex_1d.Def_NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionHomotopySmall
import Definitions.hex_b7.hex_f4.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionIter
import Definitions.hex_61.hex_cd.Def_NRR_OddSphereDegree_AlgebraicTopology_SmallChainsHomologySurjectivity
import Definitions.hex_0c.hex_34.Def_NRR_OddSphereDegree_AlgebraicTopology_SmallChainsHomologyInjectivity
import Theorems.hex_64.hex_08.Thm_P2M_SphereOddDegree_exists_d_eq_iCycles_of_homology__zero_58af7528af12
import Theorems.hex_2d.hex_31.Thm_P2M_SphereOddDegree_homology__zero_of_iCycles_eq_d_d4b940dd06ab
import Theorems.hex_5a.hex_33.Thm_SphereOddDegree_exists_small_boundary_witness
import Theorems.hex_dc.hex_0d.Thm_P2M_SphereOddDegree_AlexanderWhitney___toOrderHom_val_8ce28f5d28dd
import Theorems.hex_bd.hex_c3.Thm_P2M_SphereOddDegree___up_nat_cd9fe0aa319d
import Theorems.hex_8e.hex_0c.Thm_P2M_SphereOddDegree_homology__surjective_0dd9c236c1c7
import Theorems.hex_c2.hex_40.Thm_P2M_SphereOddDegree_singularChain__map_id_551dc785c725
import Theorems.hex_aa.hex_09.Thm_P2M_SphereOddDegree_singularHomology__map_id_d5c60d7198fc
import Theorems.hex_fe.hex_fa.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineCompLinear_zero
import Theorems.hex_78.hex_ac.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineCompMap_zero
import Theorems.hex_7f.hex_a3.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineConeContinuousMap_apply
import Theorems.hex_7d.hex_3e.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineSubdivContinuousMap_apply
import Theorems.hex_b2.hex_12.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineSubdivLinear_apply
import Theorems.hex_67.hex_e8.Thm_SphereOddDegree_AffineBarycentricSubdivision_affineSubdivMap_apply
import Theorems.hex_2a.hex_48.Thm_SphereOddDegree_AffineBarycentricSubdivision_barycentricSubdivisionChainMap_f_n
import Theorems.hex_f5.hex_96.Thm_SphereOddDegree_AffineBarycentricSubdivision_barycentricSubdivisionIterChainMap_zero
import Theorems.hex_d7.hex_ef.Thm_SphereOddDegree_AffineBarycentricSubdivision_barycentricSubdivisionIterHomotopyLinearMap_zero
import Theorems.hex_1d.hex_8c.Thm_SphereOddDegree_AffineBarycentricSubdivision_constSimplex0_continuousMap
import Theorems.hex_38.hex_d2.Thm_SphereOddDegree_AffineBarycentricSubdivision_insertLastPerm_castSucc
import Theorems.hex_68.hex_c9.Thm_SphereOddDegree_AffineBarycentricSubdivision_insertLastPerm_last
import Theorems.hex_4c.hex_f5.Thm_SphereOddDegree_AffineBarycentricSubdivision_lastFaceEquiv_apply
import Theorems.hex_1c.hex_21.Thm_SphereOddDegree_AffineBarycentricSubdivision_lastVertex_val
import Theorems.hex_db.hex_ec.Thm_SphereOddDegree_AffineBarycentricSubdivision_mvSimplexMap_affineSummandSimplex
import Theorems.hex_ef.hex_f3.Thm_SphereOddDegree_AffineBarycentricSubdivision_mvSimplexMap_barycentricSubdivSimplex
import Theorems.hex_8b.hex_9c.Thm_SphereOddDegree_AffineBarycentricSubdivision_sign_extendLastPerm
import Theorems.hex_93.hex_97.Thm_SphereOddDegree_AlexanderWhitney_awCastLeft_val
import Theorems.hex_da.hex_3c.Thm_SphereOddDegree_AlexanderWhitney_backFace_apply
import Theorems.hex_e7.hex_a9.Thm_SphereOddDegree_AlexanderWhitney_frontFace_apply
import Theorems.hex_d2.hex_59.Thm_SphereOddDegree_AlexanderWhitney_mem_awIndex
import Theorems.hex_2b.hex_75.Thm_SphereOddDegree_AlexanderWhitney_singularChainTensorSquareMap_id
import Theorems.hex_13.hex_5f.Thm_SphereOddDegree_BarycentricSubdivisionDiameter_iterVertices_zero
import Theorems.hex_a9.hex_5f.Thm_SphereOddDegree_cochainCup_eval
import Theorems.hex_e2.hex_f0.Thm_SphereOddDegree_cochainCup_one
import Theorems.hex_e5.hex_c6.Thm_SphereOddDegree_cochainCup_zero_left
import Theorems.hex_71.hex_81.Thm_SphereOddDegree_cochainCup_zero_right
import Theorems.hex_19.hex_cc.Thm_SphereOddDegree_cochainEval_add
import Theorems.hex_fe.hex_d9.Thm_SphereOddDegree_cochainEval_smul
import Theorems.hex_55.hex_5e.Thm_SphereOddDegree_cochainEval_zero
import Theorems.hex_5b.hex_39.Thm_SphereOddDegree_cochainOne_eval
import Theorems.hex_0d.hex_ce.Thm_SphereOddDegree_cochainPow_succ
import Theorems.hex_dd.hex_aa.Thm_SphereOddDegree_cochainPow_zero
import Theorems.hex_d6.hex_e1.Thm_SphereOddDegree_frontSimplex_q_zero
import Theorems.hex_bb.hex_ca.Thm_SphereOddDegree_singularCochainComplexFunctor_map_id
import Theorems.hex_30.hex_65.Thm_SphereOddDegree_singularCochainTensorSquareMap_id
import Theorems.hex_12.hex_4a.Thm_SphereOddDegree_singularCohomologyFunctor_map_id
import Theorems.hex_5c.hex_d6.Thm_SphereOddDegree_smallChainsInclusion_f_apply
attribute [local simp] P2M_SphereOddDegree_AlexanderWhitney___toOrderHom_val_8ce28f5d28dd
attribute [local simp] P2M_SphereOddDegree___up_nat_cd9fe0aa319d
attribute [local simp] P2M_SphereOddDegree_singularChain__map_id_551dc785c725
attribute [local simp] P2M_SphereOddDegree_singularHomology__map_id_d5c60d7198fc
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.affineCompLinear_zero
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.affineCompMap_zero
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.affineConeContinuousMap_apply
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.affineSubdivContinuousMap_apply
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.affineSubdivLinear_apply
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.affineSubdivMap_apply
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivisionChainMap_f_n
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivisionIterChainMap_zero
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.barycentricSubdivisionIterHomotopyLinearMap_zero
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.constSimplex0_continuousMap
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.insertLastPerm_castSucc
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.insertLastPerm_last
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.lastFaceEquiv_apply
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.lastVertex_val
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.mvSimplexMap_affineSummandSimplex
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.mvSimplexMap_barycentricSubdivSimplex
attribute [local simp] SphereOddDegree.AffineBarycentricSubdivision.sign_extendLastPerm
attribute [local simp] SphereOddDegree.AlexanderWhitney.awCastLeft_val
attribute [local simp] SphereOddDegree.AlexanderWhitney.backFace_apply
attribute [local simp] SphereOddDegree.AlexanderWhitney.frontFace_apply
attribute [local simp] SphereOddDegree.AlexanderWhitney.mem_awIndex
attribute [local simp] SphereOddDegree.AlexanderWhitney.singularChainTensorSquareMap_id
attribute [local simp] SphereOddDegree.BarycentricSubdivisionDiameter.iterVertices_zero
attribute [local simp] SphereOddDegree.cochainCup_eval
attribute [local simp] SphereOddDegree.cochainCup_one
attribute [local simp] SphereOddDegree.cochainCup_zero_left
attribute [local simp] SphereOddDegree.cochainCup_zero_right
attribute [local simp] SphereOddDegree.cochainEval_add
attribute [local simp] SphereOddDegree.cochainEval_smul
attribute [local simp] SphereOddDegree.cochainEval_zero
attribute [local simp] SphereOddDegree.cochainOne_eval
attribute [local simp] SphereOddDegree.cochainPow_succ
attribute [local simp] SphereOddDegree.cochainPow_zero
attribute [local simp] SphereOddDegree.frontSimplex_q_zero
attribute [local simp] SphereOddDegree.singularCochainComplexFunctor_map_id
attribute [local simp] SphereOddDegree.singularCochainTensorSquareMap_id
attribute [local simp] SphereOddDegree.singularCohomologyFunctor_map_id
attribute [local simp] SphereOddDegree.smallChainsInclusion_f_apply



set_option autoImplicit true
open CategoryTheory Limits AlgebraicTopology
open SphereOddDegree.AffineBarycentricSubdivision
open SphereOddDegree
variable {R : Type} [CommRing R] {X : TopCat.{0}}
set_option linter.deprecated false
namespace SphereOddDegree
theorem _root_.solution
    (R : Type) [CommRing R] (X : TopCat.{0}) (𝒰 : OpenCoverData X) (n : ℕ) :
    Function.Injective (homologyMapInDegree (smallChainsInclusion R X 𝒰) n) := by
  intro x y hxy
  obtain ⟨w, hw⟩ : ∃ w : (smallChainComplex R X 𝒰).cycles n, ((smallChainComplex R X 𝒰).homologyπ n).hom w = x - y := by
    have := SphereOddDegree.homologyπ_surjective (smallChainComplex R X 𝒰) n (x - y)
    exact this
  have hWfull : ((singularChainComplex R X).homologyπ n).hom ((HomologicalComplex.cyclesMap (smallChainsInclusion R X 𝒰) n).hom w) = 0 := by
    have hnat := HomologicalComplex.homologyπ_naturality (smallChainsInclusion R X 𝒰) n
    have hnat2 := DFunLike.congr_fun (congr_arg ModuleCat.Hom.hom hnat) w
    have h_L : ((HomologicalComplex.cyclesMap (smallChainsInclusion R X 𝒰) n ≫ (singularChainComplex R X).homologyπ n).hom) w = ((singularChainComplex R X).homologyπ n).hom ((HomologicalComplex.cyclesMap (smallChainsInclusion R X 𝒰) n).hom w) := rfl
    rw [← h_L, ← hnat2]
    have h_R : (((smallChainComplex R X 𝒰).homologyπ n ≫ HomologicalComplex.homologyMap (smallChainsInclusion R X 𝒰) n).hom) w = (HomologicalComplex.homologyMap (smallChainsInclusion R X 𝒰) n).hom (((smallChainComplex R X 𝒰).homologyπ n).hom w) := rfl
    rw [h_R]
    dsimp [homologyMapInDegree] at hxy
    rw [hw, map_sub, hxy, sub_self]
  obtain ⟨b, hb⟩ : ∃ b : singularChainGroup R X (n + 1), ((singularChainComplex R X).d (n + 1) n).hom b = ((singularChainComplex R X).iCycles n).hom ((HomologicalComplex.cyclesMap (smallChainsInclusion R X 𝒰) n).hom w) := by
    exact exists_d_eq_iCycles_of_homologyπ_zero (singularChainComplex R X) n _ hWfull
  have h_cyc_i := HomologicalComplex.cyclesMap_i (smallChainsInclusion R X 𝒰) n
  have h_cyc_i2 := congrArg (fun m => m.hom w) h_cyc_i
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at h_cyc_i2
  rw [h_cyc_i2] at hb
  have hb_bound : (singularBoundary R X n).hom b = ((smallChainsInclusion R X 𝒰).f n).hom (((smallChainComplex R X 𝒰).iCycles n).hom w) := by
    exact hb
  have h_sub_mem : ((smallChainsInclusion R X 𝒰).f n).hom (((smallChainComplex R X 𝒰).iCycles n).hom w) ∈ smallChainSubmodule R X 𝒰 n := by
    exact (((smallChainComplex R X 𝒰).iCycles n).hom w).2
  obtain ⟨bChain, hbChain_mem, hbChain_eq⟩ : ∃ bChain : singularChainGroup R X (n + 1),
      bChain ∈ smallChainSubmodule R X 𝒰 (n + 1) ∧
      (singularBoundary R X n).hom bChain = (singularBoundary R X n).hom b := by
    apply exists_small_boundary_witness
    rw [hb_bound]
    exact h_sub_mem
  set bSmall : (smallChainComplex R X 𝒰).X (n + 1) := ⟨bChain, hbChain_mem⟩
  have h_eq : ((smallChainComplex R X 𝒰).iCycles n).hom w = ((smallChainComplex R X 𝒰).d (n + 1) n).hom bSmall := by
    have h_comm := (smallChainsInclusion R X 𝒰).comm (n + 1) n
    have h_comm_app := DFunLike.congr_fun (congr_arg ModuleCat.Hom.hom h_comm) bSmall
    have h_lhs : (((smallChainsInclusion R X 𝒰).f (n + 1) ≫ (singularChainComplex R X).d (n + 1) n).hom) bSmall = (singularBoundary R X n).hom bChain := rfl
    have h_rhs : (((smallChainComplex R X 𝒰).d (n + 1) n ≫ (smallChainsInclusion R X 𝒰).f n).hom) bSmall = (((smallChainComplex R X 𝒰).d (n + 1) n).hom bSmall).val := rfl
    rw [h_lhs, h_rhs, hbChain_eq, hb_bound] at h_comm_app
    exact Subtype.ext h_comm_app
  have h_zero : ((smallChainComplex R X 𝒰).homologyπ n).hom w = 0 := by
    exact homologyπ_zero_of_iCycles_eq_d (smallChainComplex R X 𝒰) n w bSmall h_eq
  rw [h_zero] at hw
  exact eq_of_sub_eq_zero hw.symm
end SphereOddDegree
