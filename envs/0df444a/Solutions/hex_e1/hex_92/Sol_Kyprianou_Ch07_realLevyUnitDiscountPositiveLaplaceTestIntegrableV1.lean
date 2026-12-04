-- Prove2me | solution 1 for Kyprianou.Ch07.realLevyUnitDiscountPositiveLaplaceTestIntegrableV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-04T12:46:55.836486+00:00
-- url     : https://prove2.me/submissions/d33a0702-f8da-474c-bb70-7ac5746f5147

import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Theorems.hex_a2.hex_8f.Thm_Kyprianou_Ch06_Bridges_realLevyExponentialTimeTruncatedMomentV2
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- The positive spatial test in the unit-discount signed Frullani formula
is integrable for every positive real Laplace argument. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (psi : ℝ → ℂ)
    (hX : IsRealLevyProcess P X)
    (hPsi : ∀ (t : NNReal) (theta : Real),
      (∫ w, Complex.exp (Complex.I * (↑(theta * X t w) : Complex)) ∂P) =
        Complex.exp (-(↑(t : Real) : Complex) * psi theta))
    (q : ℝ) (hq : 0 < q) :
    IntegrableOn (fun t : ℝ => Real.exp (-t) *
      (∫ w, (if 0 < X t.toNNReal w then 1 - Real.exp (-q * X t.toNNReal w) else 0) ∂P) / t)
      (Ioi 0) := by
  classical
  let A : Set Omega := {w | ¬ ∀ t : NNReal,
    ContinuousWithinAt (fun u : NNReal => X u w) (Ici t) t}
  have hA : P A = 0 := by
    apply (ae_iff).mp
    filter_upwards [hX.2.2.2.2] with w hw t
    exact (hw t).1
  obtain ⟨N,hAN,hNm,hN0⟩ := exists_measurable_superset_of_null hA
  let Z (t : NNReal) (w : Omega) := if w ∈ N then 0 else X t w
  have hZm (t : NNReal) : Measurable (Z t) :=
    Measurable.ite hNm measurable_const (hX.1 t)
  have hZr (w : Omega) (t : NNReal) :
      ContinuousWithinAt (fun u : NNReal => Z u w) (Ici t) t := by
    by_cases hw : w ∈ N
    · simpa [Z,hw] using (continuousWithinAt_const :
        ContinuousWithinAt (fun _ : NNReal => (0 : Real)) (Ici t) t)
    · have hr : ∀ u : NNReal,
          ContinuousWithinAt (fun s : NNReal => X s w) (Ici u) u := by
        by_contra h
        exact hw (hAN h)
      simpa [Z,hw] using hr t
  let Y (r : Real) (w : Omega) := Z r.toNNReal w
  have hY : Measurable (fun p : Real × Omega => Y p.1 p.2) :=
    (AvramDividend.Classical.rightContinuous_measurable_sections_joint_evaluation
      Z hZm hZr).comp (measurable_fst.real_toNNReal.prodMk measurable_snd)
  have hYX (r : Real) : ∀ᵐ w ∂P, Y r w = X r.toNNReal w := by
    have hn : ∀ᵐ w ∂P, w ∉ N := by
      rw [ae_iff]
      simpa using hN0
    filter_upwards [hn] with w hw
    simp [Y,Z,hw]
  let g (z : ℝ) := if 0 < z then 1 - Real.exp (-q*z) else 0
  have hgm : Measurable g := by
    apply Measurable.ite measurableSet_Ioi
    · fun_prop
    · exact measurable_const
  have hg0 (z : ℝ) : 0 ≤ g z := by
    dsimp [g]
    split
    · exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hq]))
    · exact le_rfl
  let C : ℝ := max 1 q
  have hC : 0 ≤ C := (zero_le_one).trans (le_max_left _ _)
  have hgBound (t z : ℝ) (ht : 0 < t) : g z ≤ C * min 1 (t+|z|) := by
    by_cases hz : 0 < z
    · rw [show g z = 1-Real.exp (-q*z) by simp [g,hz]]
      have h1 : 1-Real.exp (-q*z) ≤ 1 := by linarith [Real.exp_pos (-q*z)]
      have hzq : 1-Real.exp (-q*z) ≤ q*z := by linarith [Real.add_one_le_exp (-q*z)]
      rw [abs_of_pos hz]
      by_cases htz : t+z ≤ 1
      · rw [min_eq_right htz]
        calc
          _ ≤ q*z := hzq
          _ ≤ C*z := mul_le_mul_of_nonneg_right (le_max_right _ _) hz.le
          _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hC
      · rw [min_eq_left (le_of_not_ge htz),mul_one]
        exact h1.trans (le_max_left _ _)
    · rw [show g z = 0 by simp [g,hz]]
      exact mul_nonneg hC (le_min zero_le_one (add_nonneg ht.le (abs_nonneg _)))
  let f (p : ℝ × Omega) := (Real.exp (-p.1)/max 0 p.1) * g (Y p.1 p.2)
  have hfm : Measurable f := by
    exact ((Real.continuous_exp.measurable.comp measurable_fst.neg).div
      (measurable_const.max measurable_fst)).mul (hgm.comp hY)
  have hf0 (p : ℝ × Omega) : 0 ≤ f p :=
    mul_nonneg (div_nonneg (Real.exp_pos _).le (le_max_left _ _)) (hg0 _)
  let M : Measure (ℝ × Omega) := (volume.restrict (Ioi 0)).prod P
  let F (p : ℝ × Omega) := ENNReal.ofReal (Real.exp (-p.1)/p.1 * min 1 (p.1 + |Y p.1 p.2|))
  have hFm : Measurable F := by
    apply ENNReal.measurable_ofReal.comp
    exact ((Real.continuous_exp.measurable.comp measurable_fst.neg).div measurable_fst).mul
      (measurable_const.min (measurable_fst.add hY.abs))
  have hSmall : (∫⁻ p, F p ∂M) < ⊤ := by
    rw [show M = (volume.restrict (Ioi 0)).prod P by rfl, lintegral_prod F hFm.aemeasurable]
    have h := Bridges.realLevyExponentialTimeTruncatedMomentV2 P X 1 psi zero_lt_one hX hPsi
    have hEq : (∫⁻ t in Ioi (0:ℝ), ∫⁻ w, F (t,w) ∂P) =
        (∫⁻ t in Ioi (0:ℝ), ∫⁻ w,
          ENNReal.ofReal (Real.exp (-(1:ℝ)*t)/t * min 1 (t + |X t.toNNReal w|)) ∂P) := by
      apply lintegral_congr
      intro t
      apply lintegral_congr_ae
      filter_upwards [hYX t] with w hw
      simp [F,hw]
    rwa [hEq]
  have hFin : (∫⁻ p, ENNReal.ofReal (f p) ∂M) < ⊤ := by
    rw [show M = (volume.restrict (Ioi 0)).prod P by rfl,
      lintegral_prod (fun p => ENNReal.ofReal (f p)) (ENNReal.measurable_ofReal.comp hfm).aemeasurable]
    have hBound : (∫⁻ t in Ioi (0:ℝ), ∫⁻ w, ENNReal.ofReal (f (t,w)) ∂P) ≤
        (∫⁻ t in Ioi (0:ℝ), ∫⁻ w, ENNReal.ofReal C * F (t,w) ∂P) := by
      apply setLIntegral_mono' measurableSet_Ioi
      intro t ht
      have ht' : 0 < t := ht
      apply lintegral_mono
      intro w
      change ENNReal.ofReal (f (t,w)) ≤ ENNReal.ofReal C * ENNReal.ofReal (Real.exp (-t)/t * min 1 (t+|Y t w|))
      rw [← ENNReal.ofReal_mul hC]
      apply ENNReal.ofReal_le_ofReal
      dsimp [f]
      rw [max_eq_right ht'.le]
      calc
        _ ≤ (Real.exp (-t)/t) * (C * min 1 (t + |Y t w|)) :=
          mul_le_mul_of_nonneg_left (hgBound t _ ht') (div_nonneg (Real.exp_pos _).le ht'.le)
        _ = _ := by ring
    apply lt_of_le_of_lt hBound
    have hMeas : Measurable (fun p : ℝ × Omega => ENNReal.ofReal C * F p) := measurable_const.mul hFm
    rw [← lintegral_prod _ hMeas.aemeasurable, lintegral_const_mul _ hFm]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hSmall
  have hi : Integrable f M :=
    (lintegral_ofReal_ne_top_iff_integrable hfm.aestronglyMeasurable
      (Eventually.of_forall hf0)).mp hFin.ne
  have hOuter := hi.integral_prod_left
  apply hOuter.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : 0 < t := ht
  change (∫ w, f (t,w) ∂P) =
    Real.exp (-t) * (∫ w, g (X t.toNNReal w) ∂P) / t
  have hI : (∫ w, g (Y t w) ∂P) = ∫ w, g (X t.toNNReal w) ∂P := by
    apply integral_congr_ae
    filter_upwards [hYX t] with w hw
    rw [hw]
  simp only [f,max_eq_right ht'.le,integral_const_mul,hI]
  ring
