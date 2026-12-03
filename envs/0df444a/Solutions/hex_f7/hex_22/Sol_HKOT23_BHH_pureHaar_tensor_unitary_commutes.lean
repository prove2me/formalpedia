-- Prove2me | solution 1 for HKOT23.BHH.pureHaar_tensor_unitary_commutes
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:02:41.813411+00:00
-- url     : https://prove2.me/submissions/b372f7ba-dcd8-45d5-afd3-443b59de8675

import Definitions.hex_5f.hex_33.Def_HKOT23Verified_HKOT23HaarSymmetricNormalizer
import Definitions.hex_0a.hex_1f.Def_HKOT23Verified_HKOT23MomentRepresentationNorm
import Definitions.hex_0d.hex_bb.Def_HKOT23Verified_HKOT23PureHaarSupport
import Definitions.hex_f7.hex_82.Def_HKOT23Verified_HKOT23TensorAlgebra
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
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_58.hex_ed.Thm_HKOT23_BHH_integral_matrix_sandwich
import Theorems.hex_64.hex_84.Thm_HKOT23_BHH_pureHaar_unitary_invariant
import Theorems.hex_2f.hex_c6.Thm_HKOT23_BHH_unitary_conjugation_fixed_iff
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
attribute [local instance] HKOT23.GKKT.pureHaarSourceMeasurable
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory

namespace HKOT23.BHH
open IncoherentPurity.Adaptive (HaarBasis pureHaar outer tensorPower permutationOp)





theorem outer_mulVec {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (v : Fin d → ℂ) :
    outer (A.mulVec v)=A*outer v*A.conjTranspose := by
  change Matrix.vecMulVec (A.mulVec v) (star (A.mulVec v))=
    A*Matrix.vecMulVec v (star v)*A.conjTranspose
  rw [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,Matrix.star_mulVec]







end HKOT23.BHH

end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory

namespace HKOT23.GKKT
open IncoherentPurity.Adaptive (HaarBasis pureHaar)






/-- Continuous observables are integrable under the pure-state Haar law,
since the law is the image of the compact unitary group. -/
theorem integrable_pureHaar_continuous {d : ℕ} (hd : 0 < d) (H : HaarBasis d)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : (Fin d → ℂ) → E} (hf : Continuous f) : Integrable f (pureHaar H) := by
  letI : IsProbabilityMeasure H.law := H.probability
  have hc : Continuous (fun U : IncoherentPurity.Adaptive.Unitary d =>
    fun i => U.val i ⟨0,hd⟩) := by
    exact continuous_pi (fun i => (continuous_apply (⟨0,hd⟩ : Fin d)).comp
      ((continuous_apply i).comp continuous_subtype_val))
  rw [pureHaar,dif_pos hd]
  apply (integrable_map_measure (μ := H.law) hf.aestronglyMeasurable hc.measurable.aemeasurable).mpr
  exact (hf.comp hc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

end HKOT23.GKKT

end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory

namespace HKOT23.BHH
open IncoherentPurity.Adaptive (HaarBasis pureHaar outer tensorPower permutationOp)





theorem pureHaar_tensor_integrable {d : ℕ} (hd : 0 < d) (H : HaarBasis d)
    (r : ℕ) (i j : Fin r → Fin d) :
    Integrable (fun v => tensorPower (outer v) r i j) (pureHaar H) := by
  apply GKKT.integrable_pureHaar_continuous hd H
  unfold tensorPower outer
  fun_prop









end HKOT23.BHH

end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Matrix.Norms.L2Operator

namespace HKOT23.GKKT
open IncoherentPurity.Adaptive (tensorPower)

theorem tensorPower_conjTranspose {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (r : ℕ) :
    (tensorPower A r).conjTranspose=tensorPower A.conjTranspose r := by
  ext i j
  simp [tensorPower,Matrix.conjTranspose_apply,map_prod]



theorem tensorPower_unitary {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (hA : A ∈ Matrix.unitaryGroup (Fin d) ℂ) (r : ℕ) :
    tensorPower A r ∈ Matrix.unitaryGroup (Fin r → Fin d) ℂ := by
  apply Matrix.mem_unitaryGroup_iff'.mpr
  rw [Matrix.star_eq_conjTranspose,tensorPower_conjTranspose,← tensorPower_mul]
  rw [← Matrix.star_eq_conjTranspose,hA.1,tensorPower_one]

end HKOT23.GKKT

namespace HKOT23





end HKOT23

end
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH
open IncoherentPurity.Adaptive (HaarBasis pureHaar outer tensorPower permutationOp)
attribute [local instance] HKOT23.GKKT.pureHaarSourceMeasurable

theorem solution {d : ℕ} (hd : 0 < d) (H : HaarBasis d)
    (r : ℕ) (U : IncoherentPurity.Adaptive.Unitary d) :
    tensorPower U.val r*HKOT23.BHH.pureHaarTensorMatrix H r=
      HKOT23.BHH.pureHaarTensorMatrix H r*tensorPower U.val r := by
  have hinv := HKOT23.BHH.pureHaar_unitary_invariant hd H U
  have hU : Continuous (fun v : Fin d → ℂ => U.val.mulVec v) := by fun_prop
  have hcov : tensorPower U.val r*HKOT23.BHH.pureHaarTensorMatrix H r*(tensorPower U.val r).conjTranspose=
      HKOT23.BHH.pureHaarTensorMatrix H r := by
    rw [HKOT23.GKKT.tensorPower_conjTranspose]
    unfold HKOT23.BHH.pureHaarTensorMatrix
    rw [← HKOT23.BHH.integral_matrix_sandwich (pureHaar H) (fun v => tensorPower (outer v) r)
      (HKOT23.BHH.pureHaar_tensor_integrable hd H r) (tensorPower U.val r) (tensorPower U.val.conjTranspose r)]
    ext i j
    simp only [Matrix.of_apply]
    simp_rw [← HKOT23.GKKT.tensorPower_mul,← HKOT23.BHH.outer_mulVec]
    have hf : Continuous (fun v => tensorPower (outer v) r i j) := by
      unfold tensorPower outer
      fun_prop
    have he := integral_map hU.measurable.aemeasurable hf.aestronglyMeasurable
      (μ := pureHaar H)
    rw [hinv] at he
    exact he.symm
  exact (HKOT23.BHH.unitary_conjugation_fixed_iff _ _ (HKOT23.GKKT.tensorPower_unitary U.val U.property r)).mp hcov
