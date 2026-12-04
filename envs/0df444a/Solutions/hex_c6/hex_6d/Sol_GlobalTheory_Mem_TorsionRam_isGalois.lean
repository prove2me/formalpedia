-- Prove2me | solution 1 for GlobalTheory.Mem.TorsionRam.isGalois
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T18:02:37.136756+00:00
-- url     : https://prove2.me/submissions/3b80a0e0-610b-42f9-b73c-7dacc8ab3849

import Mathlib
import Definitions.hex_cd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedCoefficientFieldInComplex
import Definitions.hex_eb.hex_9b.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_NonemptyAlgHomOfIsRayOfDvd
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_1e.hex_aa.Def_Development_AbelianVarietyTheory_PublishedTheorems_WeberRayClassFields_WeberRayFieldSt
import Definitions.hex_09.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsLineOfAddAddEqZero
import Definitions.hex_ba.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NatCastMulFinrankMemDifferentIdeal
import Definitions.hex_7e.hex_50.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DvdDiscrTorsionField
import Theorems.hex_e1.hex_5b.Thm_GlobalTheory_Mem_TorsionRam_exists_point
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Host GlobalTheory.NT GlobalTheory.Published GlobalTheory.Mem GlobalTheory.Mem.Fld
open scoped nonZeroDivisors IntermediateField
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.TorsionRam
open WeierstrassCurve WeierstrassCurve.Affine
variable {F H M : Type} [Field F] [NumberField F] [Field H] [NumberField H] [Field M] [NumberField M]
  [Algebra F H] [Algebra H M] [Algebra F M] [IsScalarTower F H M] [Algebra F ℂ] [Algebra H ℂ] [Algebra M ℂ]
  [IsScalarTower F M ℂ] [IsScalarTower H M ℂ] [IsScalarTower F H ℂ] (A : WeierstrassCurve F)
  (hsub : ∀ z ∈ torsionCoords (A.baseChange ℂ) 12, ∃ x : M, algebraMap M ℂ x = z)
  (hgen : ∀ T : Subfield M, (∀ a : H, algebraMap H M a ∈ T) →
    (∀ z : M, algebraMap M ℂ z ∈ torsionCoords (A.baseChange ℂ) 12 → z ∈ T) → ∀ z, z ∈ T)
include hsub
include hgen
namespace GlobalTheory.Mem.TorsionRam
theorem _root_.solution : IsGalois H M := by
  classical
  have hφ : ∀ (φ : M →ₐ[H] ℂ) (z : M), φ z ∈ (IsScalarTower.toAlgHom H M ℂ).fieldRange := by
    intro φ
    refine hgen ((algebraMap M ℂ).fieldRange.comap φ.toRingHom) (fun a => ⟨algebraMap H M a, ?_⟩) fun z hz => ?_
    · exact (IsScalarTower.algebraMap_apply H M ℂ a).symm.trans (φ.commutes a).symm
    · obtain ⟨x, y, h, h12, hz⟩ := exists_point A hsub hz
      have t := congrArg (Point.map (W' := A.toAffine) (φ.restrictScalars F)) h12
      rw [map_nsmul, Point.map_some, _root_.map_zero] at t
      refine hsub (φ z) ⟨φ x, φ y, _, t, hz.imp (fun e => by rw [e]) (fun e => by rw [e])⟩
  have : Normal H M := by
    refine normal_iff.2 fun x => ⟨Algebra.IsIntegral.isIntegral x, ?_⟩
    refine Polynomial.Splits.of_splits_map (algebraMap M ℂ) (IsAlgClosed.splits _) fun a ha => ?_
    have : a ∈ (minpoly H x).rootSet ℂ := by
      rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq] at ha
      exact Finset.mem_coe.2 (Multiset.mem_toFinset.2 ha)
    rw [← Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly] at this
    obtain ⟨φ, rfl⟩ := this
    exact hφ φ x
  exact IsGalois.mk
end GlobalTheory.Mem.TorsionRam
