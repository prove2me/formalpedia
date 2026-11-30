-- Prove2me | solution 1 for GlobalTheory.UnitModel.modelEx_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:44:40.479143+00:00
-- url     : https://prove2.me/submissions/73ab307b-a9ae-4089-a811-c9a168415c90

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_6c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdealPeriodLatticeOfCurveDatum
import Definitions.hex_ca.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeInvariantsPeriodPairDictionary
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_ac.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralJAndAlgebraicData
import Definitions.hex_62.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsFieldCmCurvesUnitDiscriminant
import Definitions.hex_a4.hex_61.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_AddMonoidHomEqZeroOfEventually
import Definitions.hex_8c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMemWpNormSubLtOne
import Definitions.hex_d9.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRelationGradient
import Definitions.hex_6f.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FirstOrderRigid
import Definitions.hex_50.hex_78.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsogenyNumeratorCoeffNormLeOne
import Definitions.hex_6e.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormXLeOneOfNsmulEqZero
import Definitions.hex_6b.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TorsionPointsDistinctModMaximalIdeal
import Definitions.hex_ee.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RelIndexMapMulLeftLatticeOfSqEqNeg
import Definitions.hex_e9.hex_12.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMulSqrtNegOddPolynomialIdentity
import Definitions.hex_cd.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TorsionPointTransportEmbedding
import Definitions.hex_20.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DatumCurveIntegralUnitDiscModel
import Theorems.hex_68.hex_4b.Thm_GlobalTheory_UnitModel_coeff_fstP
import Theorems.hex_11.hex_14.Thm_GlobalTheory_UnitModel_coeff_sndP
import Theorems.hex_38.hex_ca.Thm_GlobalTheory_UnitModel_norm_natCast_eq_one
import Theorems.hex_ac.hex_ca.Thm_GlobalTheory_UnitModel_norm_map_le_one
import Theorems.hex_4c.hex_93.Thm_GlobalTheory_UnitModel_exists_integral_model
import Theorems.hex_b1.hex_a7.Thm_GlobalTheory_UnitModel_invariants_mem
import Theorems.hex_81.hex_01.Thm_Formalism_FrobeniusOrbits_SplitK_bK_sq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_0a.hex_ba.Thm_GlobalTheory_CurveAlgebraic_exists_periodPair
import Theorems.hex_2b.hex_e6.Thm_GlobalTheory_CurveAlgebraic_integral_j_and_algebraic_data
import Theorems.hex_68.hex_ea.Thm_GlobalTheory_CurveLattice_lattice_of_curve
import Theorems.hex_39.hex_c6.Thm_GlobalTheory_InducedType_induced_type
import Theorems.hex_71.hex_9a.Thm_GlobalTheory_LatticeInvariants_invariants_dictionary
import Theorems.hex_f9.hex_06.Thm_GlobalTheory_NormSum_Pair_norm_nonneg
import Theorems.hex_ac.hex_7a.Thm_GlobalTheory_QuadraticZeta_exists_periodPair
import Theorems.hex_5d.hex_92.Thm_GlobalTheory_exists_integral_model
import Theorems.hex_5b.hex_30.Thm_GlobalTheory_latticeIsogeny_latticePoint
import Theorems.hex_4d.hex_95.Thm_GlobalTheory_latticePointEquiv_mk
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


attribute [local simp] GlobalTheory.UnitModel.coeff_fstP
attribute [local simp] GlobalTheory.UnitModel.coeff_sndP

set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum Polynomial
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.UnitModel
namespace GlobalTheory.UnitModel
theorem _root_.solution : ∀ D : D7, GL3Theta.modelEx D := by
  intro D p _ lam cc δ h1 _ h2
  have hD := (GlobalTheory.InducedType.induced_type D).1
  obtain ⟨L, hL, hΔ, hj⟩ := GlobalTheory.CurveAlgebraic.exists_periodPair D hD cc δ ⟨h1, h2⟩
  obtain ⟨e2, e3, -, -, hwp, -⟩ := GlobalTheory.LatticeInvariants.invariants_dictionary L _ hL
  obtain ⟨⟨-, m2, m3⟩, ht⟩ := (GlobalTheory.CurveAlgebraic.integral_j_and_algebraic_data D hD).2 cc δ ⟨h1, h2⟩
  have a2 : -(g2 (lamOf D cc δ)) / 4 ∈ Qbar := div_mem (neg_mem m2) (ofNat_mem _ 4)
  have a3 : -(g3 (lamOf D cc δ)) / 4 ∈ Qbar := div_mem (neg_mem m3) (ofNat_mem _ 4)
  let A : Qbar := ⟨_, a2⟩
  let B : Qbar := ⟨_, a3⟩
  have eA : (A : ℂ) = -L.g₂ / 4 := by rw [← e2]
  have eB : (B : ℂ) = -L.g₃ / 4 := by rw [← e3]
  have hV : wModel lam (lamOf D cc δ) = ⟨0, 0, 0, lam A, lam B⟩ := by
    rw [wModel, lamC, lamC, dif_pos a2, dif_pos a3]
  have hΔ' : -16 * (4 * A ^ 3 + 27 * B ^ 2) = 1 := Qbar.val.toRingHom.injective (by
    simp only [map_pow, map_neg, map_add, map_mul, map_ofNat, map_one]
    change -16 * (4 * (A : ℂ) ^ 3 + 27 * (B : ℂ) ^ 2) = 1
    rw [eA, eB]
    linear_combination hΔ)
  have hj' : IsIntegral ℤ ((-48 * (A : ℂ)) ^ 3) := by
    rwa [eA, show (-48 * (-L.g₂ / 4)) ^ 3 = 1728 * L.g₂ ^ 3 by ring]
  have hΔp : -16 * (4 * lam A ^ 3 + 27 * lam B ^ 2) = 1 := by
    simpa only [map_mul, map_add, map_pow, map_neg, map_ofNat, map_one] using congrArg lam hΔ'
  have d₂ : (wModel lam (lamOf D cc δ)).Δ = 1 := by
    simp only [hV, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
      WeierstrassCurve.b₈]
    linear_combination hΔp
  refine ⟨?_, fun hp hin => ⟨1, ?_⟩, fun C hC => ?_⟩
  · obtain ⟨C, E, hC, i1, i2, i3, i4, i6, hE⟩ := exists_integral_model lam A B hΔ' hj'
    refine ⟨C, ?_⟩
    simp only [GL3Theta.IsModelU, hV, hC, IsIntP, hE, norm_one]
    exact ⟨i1, i2, i3, i4, i6, trivial⟩
  · have n2 : ‖(2 : ℂ_[p])‖ = 1 := norm_natCast_eq_one (N := 2) fun h => by have := Nat.le_of_dvd two_pos h; omega
    have n3 : ‖(3 : ℂ_[p])‖ = 1 :=
      norm_natCast_eq_one (N := 3) fun h => by have := Nat.le_of_dvd three_pos h; omega
    have hA : ‖lam A‖ ≤ 1 := by
      have i0 : IsIntegral ℤ ((-48 * A) ^ 3) :=
        (isIntegral_algHom_iff (Qbar.val.toRingHom.toIntAlgHom) Subtype.val_injective).mp (by
          rw [map_pow, map_mul, map_neg, map_ofNat]; exact hj')
      have := norm_map_le_one lam i0
      rw [map_pow, map_mul, map_neg, map_ofNat, show (48 : ℂ_[p]) = 2 ^ 4 * 3 by norm_num, norm_pow, norm_mul,
        norm_neg, norm_mul, norm_pow, n2, n3, one_pow, one_mul, one_mul] at this
      exact (pow_le_one_iff_of_nonneg (norm_nonneg _) three_ne_zero).1 this
    have hB : ‖lam B‖ ≤ 1 := by
      have e : 2 ^ 4 * 3 ^ 3 * lam B ^ 2 = -1 + -(2 ^ 6 * lam A ^ 3) := by linear_combination -hΔp
      have := IsUltrametricDist.norm_add_le_max (-1 : ℂ_[p]) (-(2 ^ 6 * lam A ^ 3))
      rw [← e] at this
      simp only [norm_mul, norm_pow, norm_neg, n2, n3, one_pow, one_mul, norm_one] at this
      exact (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1
        (this.trans (max_le le_rfl (pow_le_one₀ (norm_nonneg _) hA)))
    obtain ⟨m, hm⟩ : ∃ m, D.host.d = 2 * m + 1 := ⟨D.host.d / 2, by have := D.host.hyp.2.2.2.1; omega⟩
    have hpm : ¬ p ∣ 2 * m + 1 := fun hdvd => by
      rw [GL3Theta.InertK, jacobiSym.eq_zero_iff_not_coprime.2] at hin
      · exact absurd hin (by norm_num)
      · rw [Int.neg_gcd, Int.gcd_natCast_natCast, hm, Nat.gcd_eq_right hdvd]
        omega
    have hb := Formalism.FrobeniusOrbits.SplitK.bK_sq (D.host.sqd_sq)
    obtain ⟨b, hb⟩ : ∃ b : D.host.K, b ^ 2 = -(D.host.d : D.host.K) := ⟨_, hb⟩
    have hbi : IsIntegral ℤ b := IsIntegral.of_pow two_pos (by
      rw [hb]; exact (isIntegral_natCast _).neg)
    have hbc : D.host.φ₀ (b : D.host.E) ^ 2 = -(2 * (m : ℂ) + 1) := by
      have := congrArg (D.host.φ₀.comp D.host.K.val.toRingHom) hb
      rw [map_pow, map_neg, map_natCast, hm] at this
      push_cast at this
      exact this
    have hbq : D.host.φ₀ (b : D.host.E) ∈ Qbar := mem_algebraicClosure_iff.mpr
      ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (b : D.host.E)).algHom D.host.φ₀.toRatAlgHom)
    obtain ⟨-, -, -, -, hcm⟩ := GlobalTheory.CurveLattice.lattice_of_curve D hD cc δ ⟨h1, h2⟩
    obtain ⟨wA, wB⟩ := invariants_mem hp lam L A B ⟨_, hbq⟩ m eA eB hΔ' hA hB hpm
      (Qbar.val.toRingHom.injective (by
        simp only [map_pow, map_neg, map_add, map_mul, map_ofNat, map_one, map_natCast]
        exact hbc))
      (fun l hl => (hL _).1 (hcm ⟨b, hbi⟩ l ((hL _).2 hl)))
      (fun t h3 h4 => by
        have h5 : t ∉ lamOf D cc δ := fun h => h3 ((hL _).1 h)
        rw [← (hwp t h5).1, ← (hwp t h5).2]
        exact ht t ⟨2 * m + 1, by omega, (hL _).2 h4⟩ h5)
    refine ⟨?_, ?_⟩
    · simp only [GL3Theta.IsModelU, one_smul, d₂, norm_one, IsIntP]
      simp [hV, hA, hB]
    · simp only [GL3Theta.ModelOverW, one_smul, hV]
      exact ⟨zero_mem _, zero_mem _, zero_mem _, wA, wB⟩
  · have := hC.2.2.2.2.2
    rw [WeierstrassCurve.variableChange_Δ, d₂, mul_one, norm_pow, Units.val_inv_eq_inv_val, norm_inv,
      pow_eq_one_iff_of_nonneg (by positivity) (by norm_num)] at this
    exact inv_eq_one.1 this
end GlobalTheory.UnitModel
