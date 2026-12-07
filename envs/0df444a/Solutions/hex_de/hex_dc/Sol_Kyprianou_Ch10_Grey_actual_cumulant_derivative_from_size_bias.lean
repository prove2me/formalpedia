-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.actual_cumulant_derivative_from_size_bias
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T13:47:35.926624+00:00
-- url     : https://prove2.me/submissions/9481226b-216d-4314-9c94-738a0397f518

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_12.hex_fd.Thm_Kyprianou_Ch10_Grey_conservative_of_finite_right_slope
import Theorems.hex_8e.hex_83.Thm_Kyprianou_Ch10_Grey_actual_population_first_moment
import Theorems.hex_04.hex_b8.Thm_Kyprianou_Ch10_Grey_first_moment_laplace_derivative
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.Grey

theorem solution {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (T : Mechanism.Parameters)
    (u : ℝ → Time → ℝ) (hu : Mechanism.HasCumulantODE u T)
    (hL : ∀ x t θ : Time, laplace Y x t θ = expNegMass (Real.toNNReal (u (t : ℝ) θ)) (x : Mass))
    (hk : T.killing = 0) (ρ : ℝ)
    (hρ : HasRightSlope (Mechanism.psi T) (ρ : EReal)) (hn : 0 ≤ ρ)
    (x t θ : Time) (hx : 0 < x) (hθ : 0 < θ) :
    let A := ∫ w, (Y.process t w).toReal *
      Real.exp (-(θ : ℝ) * (Y.process t w).toReal) ∂Y.law x
    HasDerivAt (fun q : ℝ => u (t : ℝ) q.toNNReal)
      (A / ((x : ℝ) * Real.exp (-(u (t : ℝ) θ * (x : ℝ))))) (θ : ℝ) := by
  let P := Y.law x
  letI : IsProbabilityMeasure P := Y.probability x
  let Z := fun w => (Y.process t w).toReal
  let L := fun q : ℝ => ∫ w, Real.exp (-q * Z w) ∂P
  let A := ∫ w, Z w * Real.exp (-(θ : ℝ) * Z w) ∂P
  have hxR : 0 < (x : ℝ) := by exact_mod_cast hx
  have hθR : 0 < (θ : ℝ) := by exact_mod_cast hθ
  have hZm : Measurable Z := (Y.measurable_coordinate t).ennreal_toReal
  have hZn (w : Ω) : 0 ≤ Z w := ENNReal.toReal_nonneg
  have hZi : Integrable Z P := (actual_population_first_moment Y T ⟨u,hu,hL⟩ hk ρ hρ hn x t hx).1
  have hFin : ∀ᵐ w ∂P, Y.process t w ≠ ⊤ := by
    apply (prob_compl_eq_zero_iff ((measurableSet_eq_fun (Y.measurable_coordinate t) measurable_const).compl)).mpr
    exact conservative_of_finite_right_slope Y T ⟨u,hu,hL⟩ hk ρ hρ x t
  have hF (q : ℝ) (hq : 0 ≤ q) : L q = Real.exp (-(u (t : ℝ) q.toNNReal * (x : ℝ))) := by
    have hI : Integrable (fun w => Real.exp (-q * Z w)) P := by
      refine (integrable_const (1 : ℝ)).mono' ?_ ?_
      · have hMeas : Measurable (fun w => Real.exp (-q * Z w)) := by fun_prop
        exact hMeas.aestronglyMeasurable
      · exact Eventually.of_forall fun w => by
          rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_one_iff.mpr (by rw [neg_mul]; exact neg_nonpos.mpr (mul_nonneg hq (hZn w)))
    have H : ENNReal.ofReal (L q) = laplace Y x t q.toNNReal := by
      change ENNReal.ofReal (∫ w, Real.exp (-q * Z w) ∂P) = _
      rw [ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
      unfold laplace
      apply lintegral_congr_ae
      filter_upwards [hFin] with w hw
      simp [expNegMass,hw,Real.coe_toNNReal _ hq,Z,neg_mul]
    rw [hL] at H
    simp only [expNegMass,ENNReal.coe_ne_top,if_false,ENNReal.coe_toReal,
      Real.coe_toNNReal _ (hu.2 (t : ℝ) t.coe_nonneg q.toNNReal).1] at H
    have hL0 : 0 ≤ L q := integral_nonneg fun _ => (Real.exp_pos _).le
    exact (ENNReal.ofReal_eq_ofReal_iff hL0 (Real.exp_pos _).le).mp H
  have hE : L (θ : ℝ) = Real.exp (-(u (t : ℝ) θ * (x : ℝ))) := by
    rw [hF _ hθR.le,Real.toNNReal_coe]
  have hD : HasDerivAt L (-A) (θ : ℝ) :=
    first_moment_laplace_derivative P Z hZm hZn hZi (θ : ℝ) hθR
  have hQ := (hD.log (hE.trans_ne (Real.exp_pos _).ne')).neg.div_const (x : ℝ)
  have heq : -(-A / L (θ : ℝ)) / (x : ℝ) =
      A / ((x : ℝ)*Real.exp (-(u (t : ℝ) θ * (x : ℝ)))) := by
    rw [hE]
    field_simp
    <;> ring
  rw [heq] at hQ
  change HasDerivAt (fun q : ℝ => -Real.log (L q) / (x : ℝ)) _ (θ : ℝ) at hQ
  refine hQ.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hθR] with q hq
  have hqR : 0 ≤ q := le_of_lt hq
  have hqE := hF q hqR
  rw [hqE,Real.log_exp,neg_neg,mul_div_cancel_right₀ _ hxR.ne']
