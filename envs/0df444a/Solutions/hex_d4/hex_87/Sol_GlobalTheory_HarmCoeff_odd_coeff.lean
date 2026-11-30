-- Prove2me | solution 1 for GlobalTheory.HarmCoeff.odd_coeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T01:57:00.92432+00:00
-- url     : https://prove2.me/submissions/0ebfbc67-ab88-4179-b3b2-b070d63dd2d7

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_75.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionPowAnalyticVectorNormLeStatement
import Definitions.hex_c4.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDerivedActionsTensorMembersStatement
import Definitions.hex_fb.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockOperatorsLieRepresentationCommuteStatement
import Definitions.hex_1a.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianSpectralPartsAnticommuteStatement
import Definitions.hex_9c.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InnerFockOmegaActionAdjointLinesStatement
import Definitions.hex_c6.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalDegreeOmActKronBlockDiagonalLeStatement
import Definitions.hex_0f.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockLoweringPartEqSubFockOperatorsStatement
import Definitions.hex_73.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PosOfPosMulInnerOnJointEigenvectorsStatement
import Definitions.hex_53.hex_10.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AnalyticOnNhdOrbitOfDerivSeqNormEq
import Definitions.hex_14.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InnerExpJointHarmPos
import Theorems.hex_a9.hex_dd.Thm_GlobalTheory_HarmCoeff_intertwine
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
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.HarmCoeff
variable {V : Type} [AddCommGroup V] [Module ℂ V] {H : Type} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] {ι : V →ₗ[ℂ] H} {u : ℝ → V →ₗ[ℂ] H} {A : Module.End ℂ V}
namespace GlobalTheory.HarmCoeff
theorem _root_.solution (h0 : u 0 = ι) (han : ∀ P, AnalyticOnNhd ℝ (fun t => u t P) Set.univ)
    (hder : ∀ P t, HasDerivAt (fun t => u t P) (u t (A P)) t) (N S K : Module.End ℂ V) (ν : ℝ)
    (hN : A * N = N * A) (hS : A * S - S * A = (-2 * ν : ℂ) • K)
    (hK : A * K - K * A = (-2 * ν : ℂ) • S)
    (aN : ∀ x y, inner ℂ (ι (N x)) (ι y) = -inner ℂ (ι x) (ι (N y)))
    (aS : ∀ x y, inner ℂ (ι (S x)) (ι y) = inner ℂ (ι x) (ι (S y)))
    (aK : ∀ x y, inner ℂ (ι (K x)) (ι y) = inner ℂ (ι x) (ι (K y)))
    (Q P : V) (hQ : N Q = S Q) (hP : N P = S P) (t : ℝ) :
    inner ℂ (ι Q) (u t (N P)) =
      ((-(Real.sinh (2 * ν * t) / (1 + Real.cosh (2 * ν * t))) : ℝ) : ℂ) *
        inner ℂ (ι Q) (u t (K P)) := by
  have e1 := intertwine h0 han hder N (-N) 0 (by simp [hN]) (fun x y => by simp [aN]) Q P t
  have e2 := intertwine h0 han hder (S + K) (S + K) (-2 * ν) (by
    push_cast
    rw [mul_add, add_mul, smul_add, ← hS, ← hK]; abel)
    (fun x y => by simp [aS, aK]) Q P t
  have e3 := intertwine h0 han hder (S - K) (S - K) (2 * ν) (by
    push_cast
    have : (2 * ν : ℂ) • (S - K) = (-2 * ν : ℂ) • K - (-2 * ν : ℂ) • S := by module
    rw [this, mul_sub, sub_mul, ← hS, ← hK]; abel)
    (fun x y => by simp [aS, aK]) Q P t
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply, map_add, map_sub,
    map_neg, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, inner_neg_left,
    ← hQ, ← hP, neg_zero, zero_mul, Real.exp_zero, Complex.ofReal_one, one_mul] at e1 e2 e3
  have hc : (1 + Real.cosh (2 * ν * t)) ≠ 0 := by
    have := Real.cosh_pos (2 * ν * t); positivity
  have hc' : ((1 + Real.cosh (2 * ν * t) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hc
  have a1 : Real.exp (-(-2 * ν) * t) = Real.cosh (2 * ν * t) + Real.sinh (2 * ν * t) := by
    rw [Real.cosh_add_sinh]; congr 1; ring
  have a2 : Real.exp (-(2 * ν) * t) = Real.cosh (2 * ν * t) - Real.sinh (2 * ν * t) := by
    rw [Real.cosh_sub_sinh]; congr 1; ring
  rw [a1] at e2
  rw [a2] at e3
  rw [Complex.ofReal_neg, Complex.ofReal_div]
  rw [Complex.ofReal_add] at e2 hc' ⊢
  rw [Complex.ofReal_sub] at e3
  rw [Complex.ofReal_one] at hc' ⊢
  field_simp
  linear_combination (-1 / 2 : ℂ) * e2 + (-1 / 2 : ℂ) * e3 - e1
end GlobalTheory.HarmCoeff
