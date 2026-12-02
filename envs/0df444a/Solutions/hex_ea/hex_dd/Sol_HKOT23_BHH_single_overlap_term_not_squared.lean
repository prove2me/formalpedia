-- Prove2me | solution 1 for HKOT23.BHH.single_overlap_term_not_squared
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T09:52:35.189165+00:00
-- url     : https://prove2.me/submissions/0e5c99fb-b39f-457f-b966-4905b79ed0a4

import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
set_option autoImplicit false
open scoped TensorProduct
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
open InnerProductSpace

theorem solution {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (u v : E) (hu : ‖u‖=1) (hv : ‖v‖=1) (huv : inner ℂ u v=(1/2:ℂ))
    (U V : F) (hU : ‖U‖=1) (hV : ‖V‖=1)
    (a : ℝ) (ha : 0 < a) (ha1 : a ≤ 1/2) :
    ¬ ‖(a:ℂ) • TensorProduct.mapL (rankOne ℂ U V)
      (rankOne ℂ u u*(1-rankOne ℂ v v))‖ ≤ a^2 := by
  let w := u-(1/2:ℂ) • v
  have huu : inner ℂ u u=1 := by rw [inner_self_eq_norm_sq_to_K,hu]; norm_num
  have hvv : inner ℂ v v=1 := by rw [inner_self_eq_norm_sq_to_K,hv]; norm_num
  have hVV : inner ℂ V V=1 := by rw [inner_self_eq_norm_sq_to_K,hV]; norm_num
  have hvu : inner ℂ v u=(1/2:ℂ) := by
    rw [← inner_conj_symm v u,huv]
    norm_num [map_ofNat]
  have hww : inner ℂ w w=(3/4:ℂ) := by
    simp only [w,inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,
      huu,hvv,huv,hvu]
    norm_num [map_ofNat]
  have hw : ‖w‖ ≤ 1 := by
    have hn := norm_sq_eq_re_inner (𝕜 := ℂ) w
    rw [hww] at hn
    norm_num at hn
    nlinarith [norm_nonneg w]
  have hres : (rankOne ℂ u u*(1-rankOne ℂ v v)) w=(3/4:ℂ) • u := by
    have huw : inner ℂ u w=(3/4:ℂ) := by
      simp only [w,inner_sub_right,inner_smul_right,huu,huv]
      norm_num
    have hvw : inner ℂ v w=0 := by
      simp only [w,inner_sub_right,inner_smul_right,hvu,hvv]
      norm_num
    change inner ℂ u (w-inner ℂ v w • v) • u=_
    rw [hvw,zero_smul,sub_zero,huw]
  let T := (a:ℂ) • TensorProduct.mapL (rankOne ℂ U V)
    (rankOne ℂ u u*(1-rankOne ℂ v v))
  have hT : T (V ⊗ₜ[ℂ] w)=((a*3/4:ℝ):ℂ) • (U ⊗ₜ[ℂ] u) := by
    simp only [T,ContinuousLinearMap.smul_apply,TensorProduct.mapL_tmul,hres,
      rankOne_apply,hVV,one_smul,TensorProduct.tmul_smul,smul_smul]
    congr 1
    push_cast
    ring
  have hinput : ‖V ⊗ₜ[ℂ] w‖ ≤ 1 := by simpa only [TensorProduct.norm_tmul,hV,one_mul] using hw
  have houtput : ‖T (V ⊗ₜ[ℂ] w)‖=a*3/4 := by
    rw [hT,norm_smul,TensorProduct.norm_tmul,hU,hu]
    simp only [Complex.norm_real,Real.norm_eq_abs,mul_one,abs_of_pos (by positivity : 0 < a*3/4)]
  intro hsmall
  have hb : ‖T (V ⊗ₜ[ℂ] w)‖ ≤ a^2*1 :=
    (T.le_opNorm _).trans (mul_le_mul hsmall hinput (norm_nonneg _) (sq_nonneg _))
  rw [houtput] at hb
  nlinarith [mul_le_mul_of_nonneg_left ha1 ha.le]
