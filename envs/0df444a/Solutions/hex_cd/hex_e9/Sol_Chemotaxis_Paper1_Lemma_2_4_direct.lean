-- Prove2me | solution 1 for Chemotaxis.Paper1.Lemma_2_4_direct
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:48:25.232434+00:00
-- url     : https://prove2.me/submissions/a441597d-1c6d-494f-bf97-3d6bdcf10b25

import Definitions.hex_ae.hex_7d.Def_Chemotaxis_Paper1_TravelingWaveDefinitions
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.Order.LiminfLimsup

set_option maxSynthPendingDepth 3

section
namespace Chemotaxis.Paper1
open Filter Topology MeasureTheory
noncomputable section
 lemma kernel_exp_neg_one_integrable (x : ℝ) :
    MeasureTheory.Integrable (fun y : ℝ => Real.exp (-1 * |x - y|)) := by
  let f : ℝ → ℝ := fun y => Real.exp (-1 * |x - y|)
  have hleft_eq : Set.EqOn (fun y : ℝ => Real.exp (-x) * Real.exp (1 * y)) f (Set.Iic x) := by
    intro y hy
    have hyx : y ≤ x := by simpa using hy
    simp only [f]; rw [abs_of_nonneg (sub_nonneg.mpr hyx), ← Real.exp_add]; congr 1; ring
  have hright_eq : Set.EqOn (fun y : ℝ => Real.exp x * Real.exp ((-1) * y)) f (Set.Ioi x) := by
    intro y hy
    have hxy : x < y := by simpa using hy
    simp only [f]; rw [abs_of_nonpos (sub_nonpos.mpr (le_of_lt hxy)), ← Real.exp_add]; congr 1; ring
  have hleft : MeasureTheory.IntegrableOn f (Set.Iic x) := by
    have h1 : MeasureTheory.IntegrableOn (fun y => Real.exp (1 * y)) (Set.Iic x) :=
      integrableOn_exp_mul_Iic (by norm_num : (0:ℝ) < 1) x
    have h2 : MeasureTheory.IntegrableOn (fun y => Real.exp (-x) * Real.exp (1 * y)) (Set.Iic x) :=
      MeasureTheory.Integrable.const_mul h1 (Real.exp (-x))
    exact h2.congr_fun hleft_eq measurableSet_Iic
  have hright : MeasureTheory.IntegrableOn f (Set.Ioi x) := by
    have h1 : MeasureTheory.IntegrableOn (fun y => Real.exp ((-1) * y)) (Set.Ioi x) :=
      integrableOn_exp_mul_Ioi (by norm_num : (-1:ℝ) < 0) x
    have h2 : MeasureTheory.IntegrableOn (fun y => Real.exp x * Real.exp ((-1) * y)) (Set.Ioi x) :=
      MeasureTheory.Integrable.const_mul h1 (Real.exp x)
    exact h2.congr_fun hright_eq measurableSet_Ioi
  have hcover : Set.Iic x ∪ Set.Ioi x = (Set.univ : Set ℝ) := by
    ext y; simp
  rw [← MeasureTheory.integrableOn_univ, ← hcover]
  exact hleft.union hright
lemma kernel_mul_const_integrable (M : ℝ) (x : ℝ) :
    MeasureTheory.Integrable (fun y => Real.exp (-1 * |x - y|) * M) :=
  (kernel_exp_neg_one_integrable x).mul_const M
lemma kernel_mul_bounded_integrable (u : ℝ → ℝ) (M : ℝ) (_hM : 0 ≤ M)
    (hu : ∀ y, |u y| ≤ M) (x : ℝ)
    (hu_meas : AEStronglyMeasurable u MeasureTheory.volume) :
    MeasureTheory.Integrable (fun y => Real.exp (-1 * |x - y|) * u y) :=
  (kernel_exp_neg_one_integrable x).mul_bdd hu_meas
    (Filter.Eventually.of_forall fun y => by simpa [Real.norm_eq_abs] using hu y)
theorem Psi_le_const_of_le {u : ℝ → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (huM : ∀ y, u y ≤ M) (x : ℝ)
    (hiu : MeasureTheory.Integrable
      (fun y => Real.exp (-Real.sqrt 1 * |x - y|) * u y)) :
    Psi u 1 1 x ≤ M := by
  have hconst_int :
      MeasureTheory.Integrable
        (fun y => Real.exp (-Real.sqrt 1 * |x - y|) * (fun _ : ℝ => M) y) := by
    simpa [Real.sqrt_one] using kernel_mul_const_integrable M x
  calc
    Psi u 1 1 x ≤ Psi (fun _ : ℝ => M) 1 1 x :=
      Psi_mono one_pos one_pos huM x hiu hconst_int
    _ = M := Psi_const hM x
theorem Psi_le_min_const_exp_of_le {u : ℝ → ℝ} {M k : ℝ}
    (hM : 0 ≤ M) (hk : 0 < k) (hk1 : k < 1)
    (huM : ∀ y, u y ≤ M)
    (huexp : ∀ y, u y ≤ Real.exp (-k * y)) (x : ℝ)
    (hiu : MeasureTheory.Integrable
      (fun y => Real.exp (-Real.sqrt 1 * |x - y|) * u y)) :
    Psi u 1 1 x ≤ min M (1 / (1 - k ^ 2) * Real.exp (-k * x)) := by
  exact le_min
    (Psi_le_const_of_le hM huM x hiu)
    (Psi_le_exp_of_le hk hk1 huexp x hiu)
theorem Psi_le_min_const_exp_of_nonneg_le {u : ℝ → ℝ} {M k : ℝ}
    (hM : 0 ≤ M) (hk : 0 < k) (hk1 : k < 1)
    (hu_cont : Continuous u)
    (hu_nonneg : ∀ y, 0 ≤ u y)
    (huM : ∀ y, u y ≤ M)
    (huexp : ∀ y, u y ≤ Real.exp (-k * y)) (x : ℝ) :
    Psi u 1 1 x ≤ min M (1 / (1 - k ^ 2) * Real.exp (-k * x)) := by
  have hiu_raw :
      MeasureTheory.Integrable (fun y => Real.exp (-1 * |x - y|) * u y) :=
    kernel_mul_bounded_integrable u M hM
      (fun y => by
        rw [abs_of_nonneg (hu_nonneg y)]
        exact huM y)
      x hu_cont.aestronglyMeasurable
  have hiu :
      MeasureTheory.Integrable
        (fun y => Real.exp (-Real.sqrt 1 * |x - y|) * u y) := by
    simpa [Real.sqrt_one] using hiu_raw
  exact Psi_le_min_const_exp_of_le hM hk hk1 huM huexp x hiu
end
end Chemotaxis.Paper1
end

open Chemotaxis.Paper1
open Filter Topology MeasureTheory
open Chemotaxis

theorem solution
    {M k : ℝ} (hM : 1 ≤ M) (hk : 0 < k) (hk1 : k < 1)
    {u : ℝ → ℝ} (hu : IsCUnifBdd u)
    (hu_nonneg : ∀ x, 0 ≤ u x)
    (hu_bound : ∀ x, u x ≤ min M (Real.exp (-k * x))) :
    ∀ x, Psi u 1 1 x ≤ min M (1 / (1 - k ^ 2) * Real.exp (-k * x)) := by
  intro x
  have hM_nonneg : 0 ≤ M := le_trans zero_le_one hM
  have huM : ∀ y, u y ≤ M := by
    intro y
    exact le_trans (hu_bound y) (min_le_left _ _)
  have huexp : ∀ y, u y ≤ Real.exp (-k * y) := by
    intro y
    exact le_trans (hu_bound y) (min_le_right _ _)
  exact
    Psi_le_min_const_exp_of_nonneg_le hM_nonneg hk hk1
      hu.1 hu_nonneg huM huexp x
