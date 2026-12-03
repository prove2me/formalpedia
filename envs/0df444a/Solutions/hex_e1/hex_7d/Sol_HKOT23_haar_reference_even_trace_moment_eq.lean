-- Prove2me | solution 1 for HKOT23.haar_reference_even_trace_moment_eq
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:14:26.150635+00:00
-- url     : https://prove2.me/submissions/84689771-1faa-4cdd-830d-b7e31365821e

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
import Theorems.hex_99.hex_99.Thm_HKOT23_measuredBatch_haar_column_law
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
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Matrix.Norms.L2Operator
namespace HKOT23
end HKOT23
open HKOT23

theorem solution {d : ℕ} (hd : 0 < d)
    (H : IncoherentPurity.Adaptive.HaarBasis d)
    (u : EuclideanSpace ℂ (Fin d)) (hu : ‖u‖=1) (m p : ℕ) (hm : 0 < m) :
    (∫ x : Fin m → Matrix.unitaryGroup (Fin d) ℂ × Fin d,
      (Matrix.trace ((Matrix.vecMulVec u.ofLp (star u.ofLp)-
        linearEstimate (fun t => (x t).1.val) (fun t => (x t).2))^(2*p))).re
        ∂HKOT23.measuredBatchLaw m (HKOT23.haarReferenceLaw H) u) =
    (∫ x, (Matrix.trace ((IncoherentPurity.Adaptive.prelim x-
        Matrix.vecMulVec u.ofLp (star u.ofLp))^(2*p))).re
      ∂Measure.pi (fun _ : Fin m => IncoherentPurity.Adaptive.uniformLaw H
        (Matrix.vecMulVec u.ofLp (star u.ofLp)))) := by
  let F := fun x : Fin m → (Fin d → ℂ) =>
    (Matrix.trace ((IncoherentPurity.Adaptive.prelim x-
      Matrix.vecMulVec u.ofLp (star u.ofLp))^(2*p))).re
  let C := fun x : Fin m → Matrix.unitaryGroup (Fin d) ℂ × Fin d =>
    fun t i => (x t).1.val i (x t).2
  have hC : Continuous C := continuous_pi (fun t =>
    (HKOT23.measuredColumn_continuous d).comp (continuous_apply t))
  have hF : Continuous F := by
    have hc := (HKOT23.GKKT.prelim_error_continuous (n := m) u).pow (2*p)
    have ht : Continuous (fun x : Fin m → (Fin d → ℂ) =>
        Matrix.trace ((IncoherentPurity.Adaptive.prelim x-
          Matrix.vecMulVec u.ofLp (star u.ofLp))^(2*p))) :=
      continuous_finsetSum _ (fun i _ =>
        (continuous_apply i).comp ((continuous_apply i).comp hc))
    exact Complex.continuous_re.comp ht
  have heq (x : Fin m → Matrix.unitaryGroup (Fin d) ℂ × Fin d) :
      (Matrix.vecMulVec u.ofLp (star u.ofLp)-
        linearEstimate (fun t => (x t).1.val) (fun t => (x t).2))^(2*p) =
      (IncoherentPurity.Adaptive.prelim (C x)-
        Matrix.vecMulVec u.ofLp (star u.ofLp))^(2*p) := by
    dsimp only [C]
    rw [HKOT23.prelim_selected_columns hm (fun t => (x t).1.val) (fun t => (x t).2),pow_mul,pow_mul]
    congr 1
    noncomm_ring
  calc
    _ = ∫ x, F (C x) ∂HKOT23.measuredBatchLaw m (HKOT23.haarReferenceLaw H) u := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun x => congrArg (fun A => (Matrix.trace A).re) (heq x))
    _ = ∫ x, F x ∂(HKOT23.measuredBatchLaw m (HKOT23.haarReferenceLaw H) u).map C :=
      (integral_map hC.measurable.aemeasurable hF.aestronglyMeasurable).symm
    _ = _ := by rw [HKOT23.measuredBatch_haar_column_law hd H u hu m]
