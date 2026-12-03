-- Prove2me | solution 1 for HKOT23.GKKT.uniform_prelim_error_bound_ae
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:20:16.861143+00:00
-- url     : https://prove2.me/submissions/a3d61dd0-176b-4ef5-a624-de3fe68c5d2d

import Definitions.hex_ae.hex_d4.Def_HKOT23Verified_Def_HKOT23_GKKTScalar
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
import Theorems.hex_33.hex_56.Thm_HKOT23_GKKT_integrable_uniformLaw_continuous
import Theorems.hex_a9.hex_00.Thm_HKOT23_GKKT_pureHaar_unit_support
import Theorems.hex_7e.hex_6c.Thm_HKOT23_GKKT_uniform_pure_probability
import Theorems.hex_83.hex_6e.Thm_HKOT23_GKKT_uniform_scalar_mean_zero
import Theorems.hex_75.hex_23.Thm_HKOT23_GKKT_uniform_scalar_moments
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped MatrixOrder ComplexOrder

namespace HKOT23.GKKT
open IncoherentPurity.Adaptive (outer pureHaar uniformLaw HaarBasis)





/-- In particular all absolute scalar moments in GKKT20 Lemma 4 are integrable. -/
theorem uniform_scalar_abs_power_integrable {d : ℕ} (hd : 0 < d) (H : HaarBasis d)
    (u z : EuclideanSpace ℂ (Fin d)) (p : ℕ) :
    Integrable (fun v => |scalarObservation u z (WithLp.toLp 2 v)|^p)
      (uniformLaw H (Matrix.vecMulVec u.ofLp (star u.ofLp))) := by
  apply integrable_uniformLaw_continuous hd H u
  unfold scalarObservation
  fun_prop

end HKOT23.GKKT

end
section
set_option autoImplicit false
open MeasureTheory
open scoped ComplexOrder MatrixOrder

namespace HKOT23.GKKT
open IncoherentPurity.Adaptive (uniformLaw HaarBasis State)



/-- All distributional hypotheses for GKKT20's scalar Bernstein step,
proved for the actual uniform POVM on a pure input, without a concentration
or moment-bound premise. -/
theorem uniform_scalar_bernstein_hypotheses {d : ℕ} (hd : 0 < d) (H : HaarBasis d)
    (u z : EuclideanSpace ℂ (Fin d)) (hu : ‖u‖=1) (hz : ‖z‖=1) :
    IsProbabilityMeasure (uniformLaw H (Matrix.vecMulVec u.ofLp (star u.ofLp))) ∧
    Integrable (fun v => scalarObservation u z (WithLp.toLp 2 v))
      (uniformLaw H (Matrix.vecMulVec u.ofLp (star u.ofLp))) ∧
    (∫ v, scalarObservation u z (WithLp.toLp 2 v)
      ∂uniformLaw H (Matrix.vecMulVec u.ofLp (star u.ofLp)))=0 ∧
    ∀ p : ℕ, 2 ≤ p →
      Integrable (fun v => |scalarObservation u z (WithLp.toLp 2 v)|^p)
        (uniformLaw H (Matrix.vecMulVec u.ofLp (star u.ofLp))) ∧
      (∫ v, |scalarObservation u z (WithLp.toLp 2 v)|^p
        ∂uniformLaw H (Matrix.vecMulVec u.ofLp (star u.ofLp))) ≤
        27*(6:ℝ)^(p-2)*(p.factorial:ℝ) := by
  refine ⟨uniform_pure_probability hd H u hu,?_,
    uniform_scalar_mean_zero hd H u z hu hz,?_⟩
  · apply integrable_uniformLaw_continuous hd H u
    unfold scalarObservation
    fun_prop
  · intro p hp
    exact ⟨uniform_scalar_abs_power_integrable hd H u z p,
      uniform_scalar_moments hd H u z hu hz p hp⟩

end HKOT23.GKKT

end
section
set_option autoImplicit false
open InnerProductSpace
open scoped Matrix.Norms.L2Operator

namespace HKOT23

theorem toEuclideanCLM_vecMulVec {d : ℕ}
    (u v : EuclideanSpace ℂ (Fin d)) :
    (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ))
      (Matrix.vecMulVec u.ofLp (star v.ofLp)) = rankOne ℂ u v := by
  ext x i
  change ((Matrix.vecMulVec u.ofLp (star v.ofLp)).mulVec x.ofLp) i =
    ((inner ℂ v x) • u).ofLp i
  simp [Matrix.vecMulVec,Matrix.mulVec,dotProduct,EuclideanSpace.inner_eq_star_dotProduct,
    Finset.mul_sum,mul_comm,mul_left_comm,mul_assoc]

theorem vecMulVec_operatorNorm {d : ℕ} (u v : EuclideanSpace ℂ (Fin d)) :
    ‖Matrix.vecMulVec u.ofLp (star v.ofLp)‖ = ‖u‖*‖v‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM,toEuclideanCLM_vecMulVec,norm_rankOne]



end HKOT23

end
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace HKOT23.GKKT
open IncoherentPurity.Adaptive (outer shadow prelim uniformLaw pureHaar HaarBasis)



theorem prelim_error_norm_bound {d n : ℕ} (hd : 0 < d) (hn : 0 < n)
    (u : EuclideanSpace ℂ (Fin d)) (hu : ‖u‖=1) (x : Fin n → (Fin d → ℂ))
    (hx : ∀ i, ‖(WithLp.toLp 2 (x i) : EuclideanSpace ℂ (Fin d))‖=1) :
    ‖prelim x-Matrix.vecMulVec u.ofLp (star u.ofLp)‖ ≤ (d:ℝ)+3 := by
  letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  have hproj (i : Fin n) : ‖outer (x i)‖=1 := by
    change ‖Matrix.vecMulVec (WithLp.toLp 2 (x i)).ofLp (star (WithLp.toLp 2 (x i)).ofLp)‖=1
    rw [HKOT23.vecMulVec_operatorNorm,hx i,mul_one]
  have hshadow (i : Fin n) : ‖shadow (x i)‖ ≤ (d:ℝ)+2 := by
    calc
      _ ≤ ‖((d:ℝ)+1) • outer (x i)‖+‖(1:Matrix (Fin d) (Fin d) ℂ)‖ := norm_sub_le _ _
      _ = _ := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),hproj,norm_one]; ring
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have hprelim : ‖prelim x‖ ≤ (d:ℝ)+2 := by
    calc
      _ = (1/(n:ℝ))*‖∑ i, shadow (x i)‖ := by
        rw [prelim,norm_smul,Real.norm_eq_abs,abs_of_pos (one_div_pos.mpr hnR)]
      _ ≤ (1/(n:ℝ))*∑ i, ‖shadow (x i)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ ≤ (1/(n:ℝ))*∑ _i : Fin n, ((d:ℝ)+2) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Finset.sum_le_sum (fun i _ => hshadow i)
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; field_simp
  have hrho : ‖Matrix.vecMulVec u.ofLp (star u.ofLp)‖=1 := by
    rw [HKOT23.vecMulVec_operatorNorm,hu,mul_one]
  have hb := norm_sub_le (prelim x) (Matrix.vecMulVec u.ofLp (star u.ofLp))
  rw [hrho] at hb
  linarith



end HKOT23.GKKT

end
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace HKOT23.GKKT
end HKOT23.GKKT
open HKOT23.GKKT
open IncoherentPurity.Adaptive (outer shadow prelim uniformLaw pureHaar HaarBasis)

theorem solution {d : ℕ} (hd : 0 < d) (H : HaarBasis d)
    (u : EuclideanSpace ℂ (Fin d)) (hu : ‖u‖=1) (n : ℕ) (hn : 0 < n) :
    ∀ᵐ x ∂Measure.pi (fun _ : Fin n => uniformLaw H (Matrix.vecMulVec u.ofLp (star u.ofLp))),
      ‖prelim x-Matrix.vecMulVec u.ofLp (star u.ofLp)‖ ≤ (d:ℝ)+3 := by
  let μ := uniformLaw H (Matrix.vecMulVec u.ofLp (star u.ofLp))
  letI : IsProbabilityMeasure μ := (HKOT23.GKKT.uniform_scalar_bernstein_hypotheses hd H u u hu hu).1
  have hs : ∀ᵐ v ∂μ, ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin d))‖=1 :=
    (withDensity_absolutelyContinuous (pureHaar H) _).ae_le (HKOT23.GKKT.pureHaar_unit_support hd H)
  have hbatch : ∀ᵐ x ∂Measure.pi (fun _ : Fin n => μ),
      ∀ i : Fin n, ‖(WithLp.toLp 2 (x i) : EuclideanSpace ℂ (Fin d))‖=1 := by
    rw [ae_all_iff]
    intro i
    exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => μ) i).ae hs
  filter_upwards [hbatch] with x hx
  exact HKOT23.GKKT.prelim_error_norm_bound hd hn u hu x hx
