-- Prove2me | solution 1 for GlobalTheory.SlopeExt.det_le_of_dense
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T11:45:28.273225+00:00
-- url     : https://prove2.me/submissions/968046a7-922c-498f-9356-610dbf089c66

import Mathlib
import Definitions.hex_7d.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsProbabilityMeasureMuPart
import Definitions.hex_cd.hex_b0.Def_Formalism_MeanHeightDescent_DivisionInequalityWithCovolume
import Definitions.hex_e8.hex_c3.Def_Formalism_MeanHeightDescent_CovolumeFullAssemblyWeighted
import Definitions.hex_a1.hex_fc.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_DeterminantCauchySchwarz
import Definitions.hex_ba.hex_2e.Def_Formalism_MeanHeightDescent_AverageDegreeBounds_GoodBadCut
import Definitions.hex_0a.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SlopeSqSubLeSlopeSqSpan
import Theorems.hex_2b.hex_cd.Thm_Formalism_DivisionValues_det_le_det_add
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
open NumberField GlobalTheory.AllWt Module TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.SlopeExt
open scoped ComplexOrder
namespace GlobalTheory.SlopeExt
theorem _root_.solution {K ι κ : Type} [Field K] [Fintype ι] [Fintype κ] {j : ℕ} (σ : K →+* ℂ) (hσ : DenseRange σ)
    (A : Matrix ι (Fin j) ℂ) (B : Matrix κ (Fin j) ℂ) (t : ℝ)
    (h : ∀ x : Fin j → K, Formalism.HermitianLatticesTheory.cnorm (A *ᵥ fun k => σ (x k)) ≤ t * Formalism.HermitianLatticesTheory.cnorm (B *ᵥ fun k => σ (x k))) :
    (Aᴴ * A).det.re ≤ t ^ (2 * j) * (Bᴴ * B).det.re := by
  have hd : DenseRange (fun (x : Fin j → K) (k : Fin j) => σ (x k)) := DenseRange.piMap fun _ => hσ
  have h1 : ∀ y : Fin j → ℂ, Formalism.HermitianLatticesTheory.cnorm (A *ᵥ y) ≤ t * Formalism.HermitianLatticesTheory.cnorm (B *ᵥ y) := fun y => by
    refine hd.induction_on y (isClosed_le ?_ ?_) h
    · unfold Formalism.HermitianLatticesTheory.cnorm Matrix.mulVec dotProduct; fun_prop
    · unfold Formalism.HermitianLatticesTheory.cnorm Matrix.mulVec dotProduct; fun_prop
  have hq : ∀ {μ : Type} [Fintype μ] (C : Matrix μ (Fin j) ℂ) (y : Fin j → ℂ),
      star y ⬝ᵥ ((Cᴴ * C) *ᵥ y) = ((Formalism.HermitianLatticesTheory.cnorm (C *ᵥ y) ^ 2 : ℝ) : ℂ) := fun C y => by
    rw [← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec, Formalism.HermitianLatticesTheory.cnorm,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simp [dotProduct, Complex.conj_mul']
  have hA := Matrix.posSemidef_conjTranspose_mul_self A
  have hB := Matrix.posSemidef_conjTranspose_mul_self B
  have hY : (((t ^ 2 : ℝ) : ℂ) • (Bᴴ * B) - Aᴴ * A).PosSemidef := by
    refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun y => ?_
    · refine IsHermitian.sub ?_ hA.isHermitian
      exact (hB.smul (Complex.zero_le_real.2 (sq_nonneg t))).isHermitian
    · rw [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, hq, hq, smul_eq_mul, ← Complex.ofReal_mul,
        ← Complex.ofReal_sub, Complex.zero_le_real, ← mul_pow, sub_nonneg]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (h1 y) 2
  have h2 := Formalism.DivisionValues.det_le_det_add hA hY
  rw [add_sub_cancel, det_smul, Fintype.card_fin, ← Complex.ofReal_pow, ← pow_mul] at h2
  have h3 := (Complex.le_def.1 h2).1
  rwa [Complex.re_ofReal_mul] at h3
end GlobalTheory.SlopeExt
