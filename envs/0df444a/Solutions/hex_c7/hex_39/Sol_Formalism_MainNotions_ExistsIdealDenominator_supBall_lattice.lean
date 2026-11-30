-- Prove2me | solution 1 for Formalism.MainNotions.ExistsIdealDenominator.supBall_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T03:27:10.597705+00:00
-- url     : https://prove2.me/submissions/8058ef19-f91d-405c-9779-c5c53703338f

import Mathlib
import Definitions.hex_a9.hex_8f.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsIdealDenominator
import Definitions.hex_2c.hex_3b.Def_Formalism_PadicSubsetSums_CentralIdempotents_CentralIdempotentIntegral
import Definitions.hex_e7.hex_d1.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWBoundedSeriesIntegral
import Definitions.hex_9f.hex_2d.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWReuse
import Definitions.hex_a2.hex_38.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWUnitBallLattice
import Definitions.hex_fb.hex_b1.Def_Formalism_SharpRestriction_LevelLetterCocycles_GaloisEquivariantKeyFunction
import Theorems.hex_3e.hex_34.Thm_Formalism_CyclotomicNorms_residueMatrixData_blockExtend_succ_succ
import Theorems.hex_22.hex_fd.Thm_Formalism_CyclotomicNorms_residueMatrixData_blockExtend_succ_zero
import Theorems.hex_4a.hex_bf.Thm_Formalism_CyclotomicNorms_residueMatrixData_blockExtend_zero_succ
import Theorems.hex_b2.hex_3c.Thm_Formalism_CyclotomicNorms_residueMatrixData_blockExtend_zero_zero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_fa.hex_04.Thm_Formalism_IrreducibleCountingLemmas_TW_unit_ball_is_lattice
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ad.hex_67.Thm_Formalism_ResultantValuation_LaplaceProof_glue_castAdd
import Theorems.hex_0d.hex_a9.Thm_Formalism_ResultantValuation_LaplaceProof_glue_natAdd
import Theorems.hex_db.hex_4d.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_castAdd
import Theorems.hex_ca.hex_0f.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_natAdd
import Theorems.hex_7f.hex_a0.Thm_P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.CyclotomicNorms.residueMatrixData.blockExtend_succ_succ
attribute [local simp] Formalism.CyclotomicNorms.residueMatrixData.blockExtend_succ_zero
attribute [local simp] Formalism.CyclotomicNorms.residueMatrixData.blockExtend_zero_succ
attribute [local simp] Formalism.CyclotomicNorms.residueMatrixData.blockExtend_zero_zero
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_zero
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_zero
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_natAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_natAdd
attribute [local simp] P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions
open Formalism Formalism.MainNotions Formalism.MainNotions.ExistsIdealDenominator
open Formalism.IrreducibleCountingLemmas.TW
variable {D : Formalism.BasicNotions.D7}
namespace Formalism.MainNotions.ExistsIdealDenominator
theorem _root_.solution {K L V Pt : Type} [NontriviallyNormedField K] [CompleteSpace K] [IsUltrametricDist K]
    [NormedField L] [IsUltrametricDist L] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (φ : K →+* L) (hφ : ∀ a, ‖φ a‖ = ‖a‖) (ev : V →+ (Pt → L))
    (hsm : ∀ (a : K) (f : V) (y : Pt), ev (a • f) y = φ a * ev f y) (hinj : Function.Injective ev)
    (ϖ : K) (hϖ : ‖ϖ‖ < 1) (hd : ∀ x : K, x ≠ 0 → ∃ n : ℤ, ‖x‖ = ‖ϖ‖ ^ n) :
    ∃ (n : ℕ) (w : Fin n → V), ∀ f : V, (∀ y, ‖ev f y‖ ≤ 1) ↔
      ∃ c : Fin n → K, (∀ t, ‖c t‖ ≤ 1) ∧ f = ∑ t, c t • w t := by
  classical
  let W : Submodule K V :=
    { carrier := {f | BddAbove (Set.range fun y => ‖ev f y‖)}
      zero_mem' := ⟨0, by rintro _ ⟨y, rfl⟩; simp⟩
      add_mem' := by
        rintro f g ⟨A, hA⟩ ⟨B, hB⟩
        refine ⟨max A B, ?_⟩
        rintro _ ⟨y, rfl⟩
        show ‖ev (f + g) y‖ ≤ _
        rw [map_add]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (hA ⟨y, rfl⟩) (hB ⟨y, rfl⟩))
      smul_mem' := by
        rintro a f ⟨A, hA⟩
        refine ⟨‖a‖ * A, ?_⟩
        rintro _ ⟨y, rfl⟩
        show ‖ev (a • f) y‖ ≤ _
        rw [hsm, norm_mul, hφ]
        exact mul_le_mul_of_nonneg_left (hA ⟨y, rfl⟩) (norm_nonneg _) }
  let sN : W → ℝ := fun f => ⨆ y, ‖ev (f : V) y‖
  have hle : ∀ (f : W) y, ‖ev (f : V) y‖ ≤ sN f := fun f y => le_ciSup f.2 y
  have hub : ∀ (f : W) (C : ℝ), 0 ≤ C → (∀ y, ‖ev (f : V) y‖ ≤ C) → sN f ≤ C :=
    fun f C hC h => Real.iSup_le h hC
  have hnn : ∀ f : W, 0 ≤ sN f := fun f => Real.iSup_nonneg fun y => norm_nonneg _
  have hmax : ∀ f g : W, sN (f + g) ≤ max (sN f) (sN g) := by
    intro f g
    refine hub _ _ (le_max_of_le_left (hnn f)) fun y => ?_
    rw [Submodule.coe_add, map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (hle f y) (hle g y))
  let nrm : AddGroupNorm W :=
    { toFun := sN
      map_zero' := le_antisymm (hub _ _ le_rfl fun y => by simp) (hnn _)
      add_le' := fun f g => (hmax f g).trans (max_le_add_of_nonneg (hnn f) (hnn g))
      neg' := fun f => by
        show (⨆ y, ‖ev ((-f : W) : V) y‖) = ⨆ y, ‖ev (f : V) y‖
        congr 1
        funext y
        rw [Submodule.coe_neg, map_neg, Pi.neg_apply, norm_neg]
      eq_zero_of_map_eq_zero' := fun f h0 => by
        apply Subtype.ext
        apply hinj
        rw [Submodule.coe_zero, map_zero]
        funext y
        have := hle f y
        rw [show sN f = 0 from h0] at this
        exact norm_le_zero_iff.1 this }
  let _ : NormedAddCommGroup W := nrm.toNormedAddCommGroup
  have hnorm : ∀ f : W, ‖f‖ = sN f := fun _ => rfl
  let _ : NormedSpace K W :=
    { norm_smul_le := fun a f => by
        rw [hnorm, hnorm]
        refine hub _ _ (mul_nonneg (norm_nonneg _) (hnn f)) fun y => ?_
        rw [Submodule.coe_smul, hsm, norm_mul, hφ]
        exact mul_le_mul_of_nonneg_left (hle f y) (norm_nonneg _) }
  have : IsUltrametricDist W :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm hmax
  obtain ⟨b, hb⟩ := unit_ball_is_lattice K W ϖ hϖ hd
  refine ⟨_, fun t => (b t : V), fun f => ⟨fun hf => ?_, ?_⟩⟩
  · have hfW : f ∈ W := ⟨1, by rintro _ ⟨y, rfl⟩; exact hf y⟩
    have h1 : ‖(⟨f, hfW⟩ : W)‖ ≤ 1 := hub _ _ zero_le_one hf
    refine ⟨fun t => b.repr ⟨f, hfW⟩ t, (hb _).1 h1, ?_⟩
    have h2 : ((∑ t, b.repr ⟨f, hfW⟩ t • b t : W) : V) = f := congrArg (Subtype.val) (b.sum_repr ⟨f, hfW⟩)
    refine h2.symm.trans ?_
    simp only [AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul]
  · rintro ⟨c, hc, rfl⟩ y
    have h1 : ‖∑ t, c t • b t‖ ≤ 1 := by
      rw [hb]
      intro t
      rw [b.repr_sum_self]
      exact hc t
    have h2 := hle (∑ t, c t • b t) y
    have h3 : ((∑ t, c t • b t : W) : V) = ∑ t, c t • (b t : V) := by
      simp only [AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul]
    rw [h3] at h2
    exact h2.trans h1
end Formalism.MainNotions.ExistsIdealDenominator
