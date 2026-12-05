-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.sourceUpperPassageLIntegralActual
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:31:37.4994+00:00
-- url     : https://prove2.me/submissions/44966be1-80ec-487a-bbc9-beda85750ace

import Theorems.hex_3b.hex_e3.Thm_Kyprianou_Ch08_StageB_sourceUpperPassageTransformV1
import Theorems.hex_76.hex_4a.Thm_Kyprianou_Ch08_StageB_strictRuinClockMeasurableAndPredictableSurvival
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Classical Topology
set_option autoImplicit false

private theorem discountMeas (p : ℝ) : Measurable (discountedAt p) := by
  have hE : Measurable (fun z : WithTop ℝ≥0 => Real.exp (-p * ((z.untopD 0 : ℝ≥0) : ℝ))) :=
    Real.continuous_exp.measurable.comp
      (measurable_const.mul (measurable_coe_nnreal_real.comp (WithTop.measurable_untopD 0)))
  have hEq : discountedAt p = fun z : WithTop ℝ≥0 =>
      if z = ⊤ then 0 else Real.exp (-p * ((z.untopD 0 : ℝ≥0) : ℝ)) := by
    funext z
    cases z with
    | top => simp [discountedAt]
    | coe u => rw [if_neg (show (u : WithTop ℝ≥0) ≠ ⊤ from WithTop.coe_ne_top)]; rfl
  rw [hEq]
  exact Measurable.ite (measurableSet_singleton ⊤) measurable_const hE

/-- The actual Chapter 8 right-continuous representative realizes the
    strict upper first-passage transform as a nonnegative integral. -/
theorem solution {Ω : Type} [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    (A : SpectrallyNegativeLevy P F)
    (D : SpectrallyNegativeModel Ω P) (hA : ∀ᵐ w ∂P, ∀ t, A.X t w = D.X t w)
    (ψ : ℝ → ℝ) (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (p a : ℝ) (hp : 0 ≤ p) (ha : 0 ≤ a) :
    (∫⁻ w, ENNReal.ofReal (discountedAt p (tauPlus A.X a w)) ∂P) =
      ENNReal.ofReal (Real.exp (-Phi ψ p * a)) := by
  let B : ℝ≥0 → Ω → ℝ := fun t w => a - A.X t w
  have hTm : Measurable (tauPlus A.X a) := by
    have hm := (strictRuinClockMeasurableAndPredictableSurvival F B
      (fun t => measurable_const.sub (A.adapted t))
      (fun w t => continuousWithinAt_const.sub (A.rightCont w t))).1
    change Measurable (fun w => sInf {u : WithTop ℝ≥0 | ∃ t : ℝ≥0,
      0 < t ∧ (t : WithTop ℝ≥0) = u ∧ a < A.X t w})
    simpa only [B,sub_neg] using hm
  let h : Ω → ℝ := fun w => discountedAt p (tauPlus A.X a w)
  have hb (z : WithTop ℝ≥0) : 0 ≤ discountedAt p z ∧ discountedAt p z ≤ 1 := by
    cases z with
    | top => simp [discountedAt]
    | coe t =>
      exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp) t.coe_nonneg)⟩
  have hInt : Integrable h P := by
    refine (integrable_const (1 : ℝ)).mono' ((discountMeas p).comp hTm).aestronglyMeasurable ?_
    exact Eventually.of_forall fun w => by
      dsimp only [h]
      rw [Real.norm_eq_abs,abs_of_nonneg (hb _).1]
      exact (hb _).2
  have hE := (sourceUpperPassageTransformV1 Ω P D ψ hψ).2 p hp a ha
  have hEq : (∫ w, h w ∂P) = ∫ w, discountedAt p (tauPlus D.X a w) ∂P := by
    apply integral_congr_ae
    filter_upwards [hA] with w hw
    simp only [h,tauPlus,hw]
  change (∫⁻ w, ENNReal.ofReal (h w) ∂P) = _
  rw [← ofReal_integral_eq_lintegral_ofReal hInt
    (Eventually.of_forall fun w => (hb (tauPlus A.X a w)).1), hEq,hE]
