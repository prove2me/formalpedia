-- Prove2me | solution 1 for HKOT23.tpe_actual_operator_tail
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:28:18.429722+00:00
-- url     : https://prove2.me/submissions/701eeb0c-277b-4214-97d4-076bc15f6267

import Definitions.hex_83.hex_a7.Def_HKOT23Verified_Def_HKOT23_MeasuredEnsembles
import Definitions.hex_e4.hex_b8.Def_HKOT23Verified_HKOT23HaarReference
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
import Definitions.hex_12.hex_e3.Def_WildeQIT_traceNorm
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_20.hex_50.Thm_HKOT23_TraceMoments_operator_tail_of_integrable_trace_moment
import Theorems.hex_47.hex_e6.Thm_HKOT23_measuredPairLaw_probability
import Theorems.hex_42.hex_83.Thm_HKOT23_tpe_actual_even_trace_moment
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped Matrix.Norms.L2Operator

namespace HKOT23

/-- Mapping measured pairs to their selected columns identifies the two
source presentations of the linear estimator, for every positive sample count. -/
theorem prelim_selected_columns {d m : ℕ} (hm : 0 < m)
    (V : Fin m → Matrix (Fin d) (Fin d) ℂ) (J : Fin m → Fin d) :
    IncoherentPurity.Adaptive.prelim (fun t i => V t i (J t))=linearEstimate V J := by
  ext i j
  simp only [IncoherentPurity.Adaptive.prelim,IncoherentPurity.Adaptive.shadow,
    IncoherentPurity.Adaptive.outer,linearEstimate,columnProjector,Matrix.vecMulVec,
    Matrix.of_apply,Matrix.sub_apply,Matrix.smul_apply,Matrix.sum_apply,Complex.real_smul]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hmC : (m:ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hm)
  push_cast
  field_simp
  <;> ring

end HKOT23

end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory

namespace HKOT23

theorem measuredColumn_continuous (d : ℕ) :
    Continuous (fun z : Matrix.unitaryGroup (Fin d) ℂ × Fin d =>
      fun i => z.1.val i z.2) := by
  apply continuous_prod_of_discrete_right.mpr
  intro j
  exact continuous_pi (fun i => (continuous_apply j).comp
    ((continuous_apply i).comp continuous_subtype_val))





end HKOT23

end
section
set_option autoImplicit false
open MeasureTheory

namespace HKOT23







theorem measuredBatchLaw_probability {d : ℕ} (m : ℕ)
    (μ : Measure (Matrix.unitaryGroup (Fin d) ℂ)) [IsProbabilityMeasure μ]
    (u : EuclideanSpace ℂ (Fin d)) (hu : ‖u‖=1) : IsProbabilityMeasure (measuredBatchLaw m μ u) := by
  letI := measuredPairLaw_probability μ u hu
  unfold measuredBatchLaw
  infer_instance

end HKOT23

end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace HKOT23.GKKT
open IncoherentPurity.Adaptive (outer shadow prelim uniformLaw HaarBasis)



theorem shadow_continuous (d : ℕ) : Continuous (shadow (d := d)) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  simp only [shadow,outer,Matrix.sub_apply,Matrix.smul_apply]
  fun_prop

theorem prelim_error_continuous {d n : ℕ} (u : EuclideanSpace ℂ (Fin d)) :
    Continuous (fun x : Fin n → (Fin d → ℂ) =>
      prelim x-Matrix.vecMulVec u.ofLp (star u.ofLp)) := by
  unfold prelim
  apply Continuous.sub _ continuous_const
  exact (continuous_finsetSum _ (fun i _ =>
    (shadow_continuous d).comp (continuous_apply i))).const_smul (1/(n:ℝ))



end HKOT23.GKKT

end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace HKOT23

theorem measured_estimator_error_continuous {d m : ℕ} (hm : 0 < m)
    (u : EuclideanSpace ℂ (Fin d)) :
    Continuous (fun x : Fin m → Matrix.unitaryGroup (Fin d) ℂ × Fin d =>
      Matrix.vecMulVec u.ofLp (star u.ofLp)-
        linearEstimate (fun t => (x t).1.val) (fun t => (x t).2)) := by
  let C := fun x : Fin m → Matrix.unitaryGroup (Fin d) ℂ × Fin d =>
    fun t i => (x t).1.val i (x t).2
  have hC : Continuous C := continuous_pi (fun t =>
    (measuredColumn_continuous d).comp (continuous_apply t))
  have hc := ((GKKT.prelim_error_continuous (n := m) u).comp hC).neg
  have he : (fun x : Fin m → Matrix.unitaryGroup (Fin d) ℂ × Fin d =>
      Matrix.vecMulVec u.ofLp (star u.ofLp)-
        linearEstimate (fun t => (x t).1.val) (fun t => (x t).2)) =
      (fun x => -(IncoherentPurity.Adaptive.prelim (C x)-
        Matrix.vecMulVec u.ofLp (star u.ofLp))) := by
    funext x
    dsimp only [C]
    rw [prelim_selected_columns hm]
    abel
  rw [he]
  exact hc

theorem measured_estimator_trace_continuous {d m : ℕ} (hm : 0 < m)
    (u : EuclideanSpace ℂ (Fin d)) (k : ℕ) :
    Continuous (fun x : Fin m → Matrix.unitaryGroup (Fin d) ℂ × Fin d =>
      Matrix.trace ((Matrix.vecMulVec u.ofLp (star u.ofLp)-
        linearEstimate (fun t => (x t).1.val) (fun t => (x t).2))^k)) := by
  have hc := (measured_estimator_error_continuous hm u).pow k
  exact continuous_finsetSum _ (fun i _ =>
    (continuous_apply i).comp ((continuous_apply i).comp hc))

end HKOT23

end
section
set_option autoImplicit false

namespace HKOT23

theorem columnProjector_isHermitian {d : ℕ} (V : Matrix (Fin d) (Fin d) ℂ)
    (j : Fin d) : (columnProjector V j).IsHermitian := by
  ext i k
  simp [columnProjector, Matrix.vecMulVec, Matrix.conjTranspose_apply, mul_comm]

theorem linearEstimate_isHermitian {d m : ℕ}
    (V : Fin m → Matrix (Fin d) (Fin d) ℂ) (J : Fin m → Fin d) :
    (linearEstimate V J).IsHermitian := by
  apply Matrix.IsHermitian.sub _ Matrix.isHermitian_one
  apply Matrix.IsHermitian.smul
  · change Matrix.conjTranspose (∑ t, columnProjector (V t) (J t)) = _
    rw [Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl (fun t _ => columnProjector_isHermitian (V t) (J t))
  · exact IsSelfAdjoint.all _









end HKOT23

end
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder
namespace HKOT23
end HKOT23
open HKOT23

theorem solution {d : ℕ} (hd : 0 < d)
    (H : IncoherentPurity.Adaptive.HaarBasis d)
    (μ : Measure (Matrix.unitaryGroup (Fin d) ℂ)) [IsProbabilityMeasure μ]
    (u : EuclideanSpace ℂ (Fin d)) (hu : ‖u‖=1)
    (m N p : ℕ) (hm : d+1 ≤ m) (hN : d+1 ≤ N) (hp : p ≤ N) (hp0 : 0 < p)
    (hsamples : 145920*(N:ℝ) ≤ (m:ℝ)) (lam : ℝ)
    (hTPE : ∀ s : ℕ, s ≤ 2*p →
      ‖averagedMoment d s μ-averagedMoment d s (HKOT23.haarReferenceLaw H)‖ ≤ lam)
    (r : ℝ) (hr : 0 < r) :
    (HKOT23.measuredBatchLaw m μ u).real
      {x | r < ‖Matrix.vecMulVec u.ofLp (star u.ofLp)-
        linearEstimate (fun t => (x t).1.val) (fun t => (x t).2)‖} ≤
      (2*(d:ℝ)*(145920*(N:ℝ)/(m:ℝ))^p+
        ((d+1+m*d^2:ℕ):ℝ)^(2*p)*(m:ℝ)*(Real.sqrt d*lam))/r^(2*p) := by
  letI := HKOT23.measuredBatchLaw_probability m μ u hu
  have hi := (HKOT23.measured_estimator_trace_continuous (by omega : 0 < m) u (2*p)).integrable_of_hasCompactSupport
    (μ := HKOT23.measuredBatchLaw m μ u) (HasCompactSupport.of_compactSpace _)
  have hri : Integrable (fun x : Fin m → Matrix.unitaryGroup (Fin d) ℂ × Fin d =>
      (Matrix.trace ((Matrix.vecMulVec u.ofLp (star u.ofLp)-
        linearEstimate (fun t => (x t).1.val) (fun t => (x t).2))^(2*p))).re)
      (HKOT23.measuredBatchLaw m μ u) := hi.re
  have hA (x : Fin m → Matrix.unitaryGroup (Fin d) ℂ × Fin d) :
      (Matrix.vecMulVec u.ofLp (star u.ofLp)-
        linearEstimate (fun t => (x t).1.val) (fun t => (x t).2)).IsHermitian :=
    (Matrix.posSemidef_vecMulVec_self_star _).isHermitian.sub (HKOT23.linearEstimate_isHermitian _ _)
  exact (HKOT23.TraceMoments.operator_tail_of_integrable_trace_moment (HKOT23.measuredBatchLaw m μ u) hd
    _ hA p hri r hr).trans (div_le_div_of_nonneg_right
      (HKOT23.tpe_actual_even_trace_moment hd H μ u hu m N p hm hN hp hp0 hsamples lam hTPE)
      (pow_pos hr _).le)
