-- Prove2me | solution 1 for GlobalTheory.JetBlock.blockBound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T20:47:57.581669+00:00
-- url     : https://prove2.me/submissions/dac08fab-0cc2-4c35-a457-f31113f704ae

import Mathlib
import Definitions.hex_73.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_PaddedWittNormSquare
import Definitions.hex_37.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColumnInclusionRenaming
import Definitions.hex_6f.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableOfUnitCoord
import Definitions.hex_7d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsMulOfApprox
import Definitions.hex_59.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormLeOfCoord
import Definitions.hex_42.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DualWeylEqSpanColProd
import Definitions.hex_74.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExtremalRowWeight
import Definitions.hex_9f.hex_ea.Def_Formalism_ThetaSupremumBounds_LiftOperatorBoundOfFockJet
import Definitions.hex_c5.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockSubstLe
import Definitions.hex_a4.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormFockLSqLe
import Theorems.hex_81.hex_11.Thm_GlobalTheory_JetBlock_norm_fockL_sq_le
import Theorems.hex_1e.hex_9f.Thm_GlobalTheory_JetBlock_fock_tensor_le
import Theorems.hex_aa.hex_67.Thm_GlobalTheory_JetBlock_normSq_eq
import Theorems.hex_73.hex_3d.Thm_GlobalTheory_JetBlock_substAdj_ten
import Theorems.hex_22.hex_a4.Thm_GlobalTheory_JetBlock_subOne_mem
import Theorems.hex_4d.hex_cc.Thm_GlobalTheory_JetBlock_subOne_le
import Theorems.hex_9e.hex_75.Thm_GlobalTheory_JetBlock_scalar_block
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_0b.hex_ab.Thm_Formalism_GradedWeylDivisibility_fockPos
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_7b.hex_91.Thm_GlobalTheory_JetBlock_fock_subst_le
import Theorems.hex_c5.hex_9f.Thm_GlobalTheory_JetPoint_coe_jetOp
import Theorems.hex_c8.hex_dc.Thm_GlobalTheory_JetPoint_jetMap_mem
import Theorems.hex_66.hex_b9.Thm_GlobalTheory_LvT_PtNorm_eN_eq
import Theorems.hex_37.hex_ec.Thm_GlobalTheory_LvT_PtNorm_eN_pos
import Theorems.hex_eb.hex_75.Thm_GlobalTheory_LvT_PtNorm_fockF_eq
import Theorems.hex_5e.hex_ff.Thm_GlobalTheory_LvT_PtNorm_fockL_nonneg
import Theorems.hex_9b.hex_8a.Thm_GlobalTheory_LvT_PtNorm_gram_dot
import Theorems.hex_73.hex_34.Thm_GlobalTheory_LvT_PtNorm_gram_psd
import Theorems.hex_8e.hex_ab.Thm_GlobalTheory_LvT_PtNorm_gram_sub_psd
import Theorems.hex_92.hex_61.Thm_GlobalTheory_LvT_PtNorm_psd_prod
import Theorems.hex_09.hex_35.Thm_GlobalTheory_NormSum_Pair_sq_nonneg
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
import Theorems.hex_3e.hex_e3.Thm_GlobalTheory_polyDerivLinear_apply
import Theorems.hex_95.hex_87.Thm_GlobalTheory_polyDeriv_C
import Theorems.hex_c7.hex_2e.Thm_GlobalTheory_polyDeriv_monomial
import Theorems.hex_6e.hex_33.Thm_GlobalTheory_polyDeriv_one
import Theorems.hex_5a.hex_23.Thm_GlobalTheory_polyDeriv_zero
import Theorems.hex_ab.hex_26.Thm_GlobalTheory_polyDeriv_zero_fun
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.lineDerivList_nil
attribute [local simp] GlobalTheory.lineDerivList_zero
attribute [local simp] GlobalTheory.polyDerivLinear_apply
attribute [local simp] GlobalTheory.polyDeriv_C
attribute [local simp] GlobalTheory.polyDeriv_monomial
attribute [local simp] GlobalTheory.polyDeriv_one
attribute [local simp] GlobalTheory.polyDeriv_zero
attribute [local simp] GlobalTheory.polyDeriv_zero_fun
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
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Ker
open Formalism.REAL (fockF)
open GlobalTheory.SubstMem (padRows)
open GlobalTheory.IndefiniteRowSideFullHecke.SubstitutionAdjoint (substAdj sharp ptTable)
open GlobalTheory.IndefiniteRowSideFullHecke.PaddedWittNormSquare
open GlobalTheory.LvT.PtNorm (eN eN_pos eN_eq fockF_eq fockL_nonneg gram gram_dot gram_psd gram_sub_psd psd_prod)
open GlobalTheory.JetPoint (expL expR)
open scoped Matrix ComplexOrder ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.JetBlock
variable {ι : Type} [Fintype ι] {a b : ℕ}
namespace GlobalTheory.JetBlock
theorem _root_.solution : BlockBound := by
  intro ι _ a b hab lam ν lam' s' s hw hg G S r Om cD hG hr hS hOm hc v
  set n : ι → ℕ := fun τ => lastEntry (ν τ) with hn
  let T : (ι → Matrix (Fin a) (Fin b) ℂ) → Pol ℂ ι a →ₗ[ℂ] Pol ℂ ι b := fun ap =>
    (substAdj hab ap).toLinearMap ∘ₗ LinearMap.mulRight ℂ (∏ τ, frDet ℂ a τ ^ n τ)
  have hmem : jetMap (jetC cD G) n (v : Pol ℂ ι a) ∈ VV ℂ lam' := by
    refine GlobalTheory.JetPoint.jetMap_mem hab n _ _ (fun ap => ?_) _
    have : VV ℂ lam ≤ (VV ℂ lam').comap (T ap) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨f, hf, rfl⟩
      exact Submodule.subset_span ⟨_, fun τ => subOne_mem hab (hw τ) (hg τ) (ap τ) (hf τ), substAdj_ten hab ap n f⟩
    exact this v.2
  rw [normSq_eq, normSq_eq, GlobalTheory.JetPoint.coe_jetOp _ _ _ _ _ hmem]
  set w := jetMap (jetC cD G) n (v : Pol ℂ ι a) with hwdef
  have hE : 0 < ∏ τ, eN (lam τ) := Finset.prod_pos fun τ _ => eN_pos _
  have hE' : 0 < ∏ τ, eN (lam' τ) := Finset.prod_pos fun τ _ => eN_pos _
  have hv0 : 0 ≤ (fockL (v : Pol ℂ ι a) (v : Pol ℂ ι a)).re := (Complex.le_def.mp (fockL_nonneg _)).1
  have ht0 : 0 ≤ tmax b ν Om S := by
    unfold tmax
    refine mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun τ _ => ?_)
    have := hOm τ
    positivity
  by_cases hw0 : w = 0
  · rw [hw0, map_zero, Complex.zero_re, zero_div]
    positivity
  have hv1 : (v : Pol ℂ ι a) ≠ 0 := fun h => hw0 (by rw [hwdef, h, map_zero])
  have hpos : ∀ {k : ℕ} {p : Pol ℂ ι k}, p ≠ 0 → 0 < (fockL p p).re := fun {k p} hp => by
    rw [← fockF_eq]
    exact (fockPos _ p hp).1
  set Nw := (fockL w w).re with hNw
  set Nv := (fockL (v : Pol ℂ ι a) (v : Pol ℂ ι a)).re with hNv
  have hNw0 : 0 < Nw := hpos hw0
  have hNv0 : 0 < Nv := hpos hv1
  set D := Nw * ((∏ τ, eN (lam' τ)) / (∏ τ, eN (lam τ)) * Nv) with hD
  have hD0 : 0 < D := by positivity
  have hnorm : ∀ q, ‖((((√D)⁻¹ : ℝ) : ℂ) • fockL w) q‖ ^ 2 = ‖fockL w q‖ ^ 2 / D := fun q => by
    rw [LinearMap.smul_apply, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt hD0.le, div_eq_inv_mul]
  have key := scalar_block hab lam ν lam' s' s hw G S r Om cD hG hr hS hOm hc v.2
    ((((√D)⁻¹ : ℝ) : ℂ) • fockL w) (fun ap => by
      have h1 := fock_tensor_le lam (fun τ => subOne hab (ap τ) (n τ)) _
        (fun τ f hf => subOne_le hab (hw τ) (hg τ) (ap τ) hf) (T ap) (substAdj_ten hab ap n) v.2
      refine le_of_sq_le_sq ?_ (Finset.prod_nonneg fun τ _ => Finset.prod_nonneg fun i _ =>
        pow_nonneg ((fock_subst_le hab _).choose_spec.1 i) _)
      rw [hnorm, div_le_iff₀ hD0]
      refine (norm_fockL_sq_le _ _).trans ((mul_le_mul_of_nonneg_left h1 hNw0.le).trans (le_of_eq ?_))
      rw [Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_pow, hD]
      ring)
  have hww : fockL w w = (Nw : ℂ) :=
    Complex.ext (by simp [hNw]) (by simpa using (Complex.le_def.mp (fockL_nonneg w)).2.symm)
  rw [hnorm, ← hwdef, hww, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_le_iff₀ hD0, hD, sq,
    mul_left_comm] at key
  have h2 := le_of_mul_le_mul_left key hNw0
  rw [div_le_iff₀ hE']
  refine h2.trans (le_of_eq ?_)
  ring
end GlobalTheory.JetBlock
