-- Prove2me | solution 1 for GlobalTheory.ThetaConj.conj_iop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:05:57.294566+00:00
-- url     : https://prove2.me/submissions/b529b338-6c04-4be8-abe7-2bb8eae1aab6

import Mathlib
import Definitions.hex_7d.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutesStatement
import Definitions.hex_92.hex_40.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisConjTorsionTranslatesOddThetaProductStatement
import Definitions.hex_fa.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaComplexConjugationCompatibleStatement
import Definitions.hex_9c.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaTaylorCoeffAlgebraicAndConjugateStatement
import Definitions.hex_8f.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpaceSelfDualPairAtMostLineStatement
import Definitions.hex_6d.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GalStarComplexMultiplicationPointsStatement
import Definitions.hex_4e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisTaylorSeriesCanonicalOddThetaAllStatement
import Definitions.hex_eb.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralJAndAlgebraicDataStatement
import Definitions.hex_1b.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatumStatement
import Definitions.hex_a6.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniquenessStatement
import Definitions.hex_fd.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TaylorCoeffConjugateSeriesStatement
import Definitions.hex_f6.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTranslationIntertwinerUnitaryStatement
import Definitions.hex_f1.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoordsAlongOrthonormalRealSubfieldBasisStatement
import Definitions.hex_85.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OrthoProductThetaMemThetaSpaceOfLatticeStatement
import Definitions.hex_d5.hex_25.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HalfPeriodThetaDifferentiableAndSignedTranslateIStatement
import Definitions.hex_25.hex_09.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSumTaylorCoordinateSpaceEntireStatement
import Definitions.hex_27.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ConjProdCompLinearFormsOfCoeffConjStatement
import Definitions.hex_f9.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsAlgClosureEmbeddingExtendingOnAlgebraicStatement
import Definitions.hex_30.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHomLatticeCommensurableOrthonormalStatement
import Definitions.hex_69.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaIntertwinerPairEqSumCorrespondingRepresentaStatement
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TwistedTranslateClassInvariantOfMemThetaSpaceStatement
import Definitions.hex_29.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ConjugateLatticeEqClosureIndependentPairStatement
import Definitions.hex_28.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TorsionTranslateMemThetaPullbackSpanStatement
import Definitions.hex_d6.hex_66.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormalisedThetaPullbackMemTorsionTranslatesSpanAStatement
import Definitions.hex_33.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TorsionMapCarriesTorusLatticesStatement
import Definitions.hex_df.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TorsionTranslatesSpanTaylorCoeffsAlgebraicStatement
import Definitions.hex_e5.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegerMapEqHalfOneAddSqrt
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_18.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_PderivIterEqPderivListOfDifferentiableOn
import Definitions.hex_b2.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsTraceCompatibleTorusEmbeddingStandardTorus
import Definitions.hex_d4.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaVacuaConjugatesCmPoints
import Theorems.hex_e5.hex_52.Thm_GlobalTheory_ThetaConj_CjF_unique
import Theorems.hex_81.hex_99.Thm_GlobalTheory_ThetaConj_smul_mem_LaS
import Theorems.hex_3f.hex_4e.Thm_GlobalTheory_ThetaConj_nsmul_mem_LaB
import Theorems.hex_4c.hex_fd.Thm_GlobalTheory_ThetaConj_nsmul_mem_LaS
import Theorems.hex_c9.hex_15.Thm_GlobalTheory_ThetaConj_finiteIndex_of
import Theorems.hex_b2.hex_6e.Thm_GlobalTheory_ThetaConj_galRel_all
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_08.hex_e3.Thm_Formalism_PairingDivisionLocalBalance_GeV_mul
import Theorems.hex_fe.hex_4f.Thm_Formalism_PairingDivisionLocalBalance_GeV_sum
import Theorems.hex_a7.hex_05.Thm_GlobalTheory_ConjPoint_IsConj_mul
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_00.hex_d6.Thm_GlobalTheory_HasQExpansion_unique
import Theorems.hex_d8.hex_43.Thm_GlobalTheory_HasUnitLeadingExpansion_mul
import Theorems.hex_58.hex_0f.Thm_GlobalTheory_IsSymplecticFamily_sum
import Theorems.hex_fc.hex_da.Thm_GlobalTheory_JetConj_JetRel_mul
import Theorems.hex_e6.hex_34.Thm_GlobalTheory_JetConj_JetRel_of_pow
import Theorems.hex_0d.hex_2b.Thm_GlobalTheory_ProdThetaConj_ConjPair_sum
import Theorems.hex_80.hex_28.Thm_GlobalTheory_T_exists_integer_map_eq_halfOneAddSqrt
import Theorems.hex_5c.hex_3c.Thm_GlobalTheory_T_idealPeriodLattice_of_curveDatum
import Theorems.hex_1a.hex_90.Thm_GlobalTheory_T_inducedType_thetaGenusOne_permutes
import Theorems.hex_3f.hex_dc.Thm_GlobalTheory_T_thetaIntertwiner_pair_eq_sum_corresponding_representatives
import Theorems.hex_fc.hex_38.Thm_GlobalTheory_T_theta_space_selfDual_pair_at_most_line
import Theorems.hex_75.hex_c5.Thm_GlobalTheory_T_torsionTranslate_mem_thetaPullbackSpan
import Theorems.hex_54.hex_69.Thm_GlobalTheory_T_twistedTranslateClassInvariant_of_mem_thetaSpace
import Theorems.hex_18.hex_3c.Thm_GlobalTheory_ThetaConj_CjF_mul
import Theorems.hex_48.hex_28.Thm_GlobalTheory_ThetaConj_CjF_sum
import Theorems.hex_89.hex_d2.Thm_GlobalTheory_ThetaConj_Comm_mul
import Theorems.hex_20.hex_b2.Thm_GlobalTheory_ThetaConj_cj_mem
import Theorems.hex_e7.hex_93.Thm_GlobalTheory_ThetaConj_cj_mul
import Theorems.hex_c2.hex_35.Thm_GlobalTheory_ThetaConj_isTraceCompatibleTorusEmbedding_standardTorus
import Theorems.hex_5b.hex_30.Thm_GlobalTheory_latticeIsogeny_latticePoint
import Theorems.hex_4d.hex_95.Thm_GlobalTheory_latticePointEquiv_mk
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_3e.hex_e3.Thm_GlobalTheory_polyDerivLinear_apply
import Theorems.hex_95.hex_87.Thm_GlobalTheory_polyDeriv_C
import Theorems.hex_c7.hex_2e.Thm_GlobalTheory_polyDeriv_monomial
import Theorems.hex_6e.hex_33.Thm_GlobalTheory_polyDeriv_one
import Theorems.hex_5a.hex_23.Thm_GlobalTheory_polyDeriv_zero
import Theorems.hex_ab.hex_26.Thm_GlobalTheory_polyDeriv_zero_fun
import Theorems.hex_50.hex_30.Thm_PI_PrimeLogOverPWork_l3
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.latticeIsogeny_latticePoint
attribute [local simp] GlobalTheory.latticePointEquiv_mk
attribute [local simp] GlobalTheory.lineDerivList_nil
attribute [local simp] GlobalTheory.lineDerivList_zero
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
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
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.ThetaConj
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.ThetaConj
variable {D : D7} {N N' r : ℕ}
namespace GlobalTheory.ThetaConj
theorem _root_.solution {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (hc : Crv D cc δ) (ρ : Qbar →ₐ[ℚ] ℂ)
    {b : Fin r → Matrix (Fin N') (Fin N) D.host.E} (hb : OnB D b) {F : VC D N N' → ℂ}
    (hF : F ∈ Tr D (tor0 D cc δ) b) {k : ℕ} (hk : 0 < k)
    {Y₁ Y₂ : Set (Matrix (Fin N') (Fin N) D.host.E)} (h₁ : Comm D b k Y₁) (h₂ : Comm D b k Y₂)
    (k₁ : KLat D (tor0 D cc δ) (LaS D (tor0 D cc δ) Y₁))
    (k₂ : KLat D (tor0 D cc δ) (LaS D (tor0 D cc δ) Y₂))
    (hth : F ∈ ThSp D (tor0 D cc δ) (LaS D (tor0 D cc δ) Y₁)) :
    Iop D (tor0 D cc δ) (LaS D (tor0 D cc δ) Y₁) (LaS D (tor0 D cc δ) Y₂) F ∈ Tr D (tor0 D cc δ) b ∧
    ∃ F', CjF D Qbar ρ F F' ∧
      F' ∈ ThSp D (torConj D (tor0 D cc δ) Qbar ρ) (LaS D (torConj D (tor0 D cc δ) Qbar ρ) Y₁) ∧
      ∃ sg : ℂ, (sg = 1 ∨ sg = -1) ∧
        CjF D Qbar ρ (Iop D (tor0 D cc δ) (LaS D (tor0 D cc δ) Y₁) (LaS D (tor0 D cc δ) Y₂) F)
          fun z => sg * Iop D (torConj D (tor0 D cc δ) Qbar ρ) (LaS D (torConj D (tor0 D cc δ) Qbar ρ) Y₁)
            (LaS D (torConj D (tor0 D cc δ) Qbar ρ) Y₂) F' z := by
  have hG := (GlobalTheory.T.inducedType_thetaGenusOne_permutes D).1
  have hT := isTraceCompatibleTorusEmbedding_standardTorus D hG cc δ
  have hst := (GlobalTheory.T.idealPeriodLattice_of_curveDatum D hG cc δ hc).2.2.2.2
  obtain ⟨F', hFF, R, hsub, hR⟩ := galRel_all hc ρ hb hF hk
  obtain ⟨-, a2, a3, a4⟩ := hR Y₁ h₁ k₁
  obtain ⟨b1, b2, -, b4⟩ := hR Y₂ h₂ k₂
  obtain ⟨-, -, l1, -, l2, -, l3⟩ := GlobalTheory.T.theta_space_selfDual_pair_at_most_line D hG cc δ hc N N' _ k₂
  have hB : ∀ x ∈ LaS D (tor0 D cc δ) Y₂, k • x ∈ LaB D (tor0 D cc δ) b := fun x hx =>
    nsmul_mem_LaB hT hst h₂ hx
  have hfin := finiteIndex_of (A₁ := LaS D (tor0 D cc δ) Y₁) l2 (Nat.mul_pos hk hk) fun x hx => by
    rw [mul_nsmul]; exact nsmul_mem_LaS hT h₁ (hB x hx)
  obtain ⟨a, ha⟩ := GlobalTheory.T.exists_integer_map_eq_halfOneAddSqrt D
  have hri := GlobalTheory.T.twistedTranslateClassInvariant_of_mem_thetaSpace D _ N N' _ _ F l3
    (fun x hx y hy => l1 _ (smul_mem_LaS (fun w hw => ha ▸ hst a w hw) hx) y hy) hth
  have hiff : ∀ x x' y y', R x x' → R y y' → (x - y ∈ LaS D (tor0 D cc δ) Y₁ ↔
      x' - y' ∈ LaS D (torConj D (tor0 D cc δ) Qbar ρ) Y₁) := fun x x' y y' hx hy =>
    a3 _ _ (hsub _ _ _ _ hx hy)
  have hri' : RepInd D (torConj D (tor0 D cc δ) Qbar ρ) (LaS D (torConj D (tor0 D cc δ) Qbar ρ) Y₁)
      (LaS D (torConj D (tor0 D cc δ) Qbar ρ) Y₂) F' := by
    intro x' hx' y' hy' hd
    obtain ⟨x, hx, rx⟩ := b2 x' hx'
    obtain ⟨y, hy, ry⟩ := b2 y' hy'
    have e := hri x hx y hy ((hiff _ _ _ _ rx ry).2 hd)
    exact (b4 _ _ rx hx).unique (e ▸ b4 _ _ ry hy)
  obtain ⟨n, x, x', hx, e1, e2⟩ := GlobalTheory.T.thetaIntertwiner_pair_eq_sum_corresponding_representatives D _ _ N N' _ _ _ _ F F' R hfin hri hri' b1 b2 hiff
  have hsq : ((Real.sqrt (n : ℝ) : ℝ) : ℂ) * ((Real.sqrt (n : ℝ) : ℝ) : ℂ) = n := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg n)]; simp
  have hsm : ((Real.sqrt (n : ℝ) : ℝ) : ℂ) ∈ Qbar := by
    rw [mem_algebraicClosure_iff]
    refine IsAlgebraic.of_pow two_pos ?_
    rw [sq, hsq]
    exact isAlgebraic_nat n
  have him := inv_mem hsm
  refine ⟨?_, F', hFF, ⟨hFF.2.1, fun y' hy' => ?_⟩, ?_⟩
  · rw [e1]
    have hal : ∀ i, al D (tor0 D cc δ) (x i) ∈ Qbar := fun i => zpow_mem (neg_mem (one_mem _)) _
    have := Submodule.smul_mem _ (⟨_, him⟩ : Qbar) (Submodule.sum_mem _ (t := Finset.univ) fun i _ =>
      Submodule.smul_mem _ (⟨_, hal i⟩ : Qbar)
        (GlobalTheory.T.torsionTranslate_mem_thetaPullbackSpan D cc δ hc N N' r b hb F hF (x i) k hk (hB _ (hx i).1)))
    convert this using 1
    funext z
    simp only [Pi.smul_apply, Finset.sum_apply]
    rfl
  · obtain ⟨y, hy, ry⟩ := a2 y' hy'
    have h := a4 _ _ ry hy
    have e : aU D (tor0 D cc δ) y F = F := funext (hth.2 y hy)
    rw [e] at h
    exact congrFun (h.unique hFF)
  · have h := (CjF.sum Finset.univ fun i _ => b4 _ _ (hx i).2.2 (hx i).1).mul him
    have hs : cj Qbar ρ ((Real.sqrt (n : ℝ) : ℝ) : ℂ)⁻¹ ^ 2 = ((Real.sqrt (n : ℝ) : ℝ) : ℂ)⁻¹ ^ 2 := by
      rw [sq, sq, ← cj_mul ρ him him, ← mul_inv, hsq, cj_mem ρ (inv_mem (natCast_mem _ n))]
      have : (⟨(n : ℂ)⁻¹, inv_mem (natCast_mem _ n)⟩ : Qbar) = (n : Qbar)⁻¹ := rfl
      rw [this, map_inv₀, map_natCast]
    rw [e1, e2]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hs with hs | hs
    · refine ⟨1, Or.inl rfl, ?_⟩
      rw [hs] at h
      simpa only [one_mul] using h
    · refine ⟨-1, Or.inr rfl, ?_⟩
      rw [hs] at h
      simpa only [neg_mul, one_mul] using h
end GlobalTheory.ThetaConj
