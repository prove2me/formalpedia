-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.result_10_7
-- status  : ACCEPTED   (disprove)
-- author  : @pageman
-- created : 2026-12-08T16:25:07.914944+00:00
-- url     : https://prove2.me/submissions/ca0343c3-5fac-4670-88f7-bbfb1e885aa6

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (IsScaleFunction MechanismGrows extinction upcross)

private noncomputable def decline : CSBPRaw Time where
  process t ω := (ω : Mass) * ENNReal.ofReal (Real.exp (-(t : ℝ)))
  law := Measure.dirac
  probability _ := inferInstance
  measurable_coordinate t := ENNReal.continuous_coe.measurable.mul measurable_const
  starts_at x := by simp

private def mechanism : Mechanism.Parameters where
  killing := 0
  drift := -1
  gaussianVariance := 0
  jumps := 0
  no_zero_atom := by simp
  second_order_integrable := by simp

private theorem psi_eq (θ : Time) : Mechanism.psi mechanism θ = (θ : ℝ) := by
  simp [Mechanism.psi, mechanism]

private theorem identified : HasIdentifiedMechanism decline mechanism := by
  let u : ℝ → Time → ℝ := fun t θ => (θ : ℝ) * Real.exp (-t)
  refine ⟨u, ⟨?_, ?_⟩, ?_⟩
  · simp [u]
  · intro t ht θ
    have hp : 0 ≤ u t θ := by dsimp [u]; positivity
    refine ⟨hp, ?_⟩
    rw [psi_eq, Real.coe_toNNReal _ hp]
    have h := (((hasDerivAt_id t).neg).exp.const_mul (θ : ℝ)).hasDerivWithinAt (s := Ici 0)
    simpa [u, Pi.neg_apply, mul_neg] using h
  · intro x t θ
    unfold laplace
    change (∫⁻ w, expNegMass θ (decline.process t w) ∂ Measure.dirac x) =
      expNegMass (Real.toNNReal (u (t : ℝ) θ)) (x : Mass)
    rw [lintegral_dirac]
    have hp : 0 ≤ u (t : ℝ) θ := by dsimp [u]; positivity
    have hfin : decline.process t x ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top
    simp only [expNegMass, hfin, ENNReal.coe_ne_top, if_false]
    simp only [decline, ENNReal.toReal_mul,
      ENNReal.coe_toReal, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.coe_toNNReal _ hp]
    congr 2
    simp [u]
    ring

private theorem constantScale : IsScaleFunction mechanism 0 (fun _ => 1) := by
  refine ⟨by simp, ?_⟩
  intro θ hθ
  rw [psi_eq, NNReal.coe_zero] at hθ
  simp only [ENNReal.ofReal_one, mul_one, psi_eq, NNReal.coe_zero, sub_zero]
  have hθ' : -(θ : ℝ) < 0 := neg_lt_zero.mpr hθ
  have hmeas : Measurable (fun z : ℝ => Real.exp (-((θ : ℝ) * z))) := by fun_prop
  have heq : (fun z : ℝ => Real.exp (-((θ : ℝ) * z))) =
      fun z => Real.exp (-(θ : ℝ) * z) := by ext z; rw [neg_mul]
  rw [← ofReal_integral_eq_lintegral_ofReal (by rw [heq]; exact integrableOn_exp_mul_Ioi hθ' 0)
    (Eventually.of_forall fun z => (Real.exp_pos _).le)]
  rw [heq, integral_exp_mul_Ioi hθ' 0]
  simp [div_eq_mul_inv]

private theorem noExtinction : extinction decline (1 : Time) = ⊤ := by
  unfold extinction
  have h : {t : Mass | t ≠ ⊤ ∧ 0 < t ∧ decline.process t.toNNReal 1 = 0} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro t ht
    have hz := ht.2.2
    simp [decline, ENNReal.ofReal_eq_zero, (Real.exp_pos _).not_ge] at hz
  simp [h]

theorem solution : ¬ Kyprianou.Ch10.StageD1Certificates.certTheorem10_7 := by
  classical
  intro H
  have h := H Time (inferInstance : MeasurableSpace Time) decline mechanism
  have grow : MechanismGrows mechanism := by
    unfold MechanismGrows
    simp only [psi_eq]
    exact NNReal.tendsto_coe_atTop.mpr tendsto_id
  have heq := (h identified rfl grow 1 2 0 (by norm_num) (by norm_num)
      (fun _ => 1) constantScale (by norm_num)).2
  have hout : (1 : Time) ∉ {ω | extinction decline ω < upcross decline 2 ω} := by
    change ¬ extinction decline 1 < upcross decline 2 1
    simp [noExtinction]
  rw [show decline.law 1 = Measure.dirac (1 : Time) from rfl,
      restrict_dirac, if_neg hout, lintegral_zero_measure] at heq
  norm_num at heq
