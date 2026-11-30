-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerF.positivePartLaplaceFromFull
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T09:30:06.843225+00:00
-- url     : https://prove2.me/submissions/b4e74651-7882-4cfe-9a44-a462aeb3d691

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- Subtract the zero atom from the full Laplace integral of a finite measure supported on the nonnegative half-line. -/
theorem solution
    (G : Measure ℝ) [IsFiniteMeasure G] (b : ℝ) (hb : 0 ≤ b)
    (hs : G (Iio 0) = 0) (l m : ℝ) (hl : 0 ≤ l) (hm : 0 ≤ m)
    (ha : G {0} = ENNReal.ofReal m)
    (hL : (∫⁻ z, ENNReal.ofReal (Real.exp (-b*z)) ∂G) = ENNReal.ofReal l) :
    (∫ z in Ioi (0 : ℝ), Real.exp (-b*z) ∂G) = l - m := by
  have hn : ∀ᵐ z ∂G, 0 ≤ z := by
    rw [ae_iff]
    simpa [not_le, Iio] using hs
  have hi : Integrable (fun z : ℝ => Real.exp (-b*z)) G := by
    apply Integrable.of_bound (by fun_prop) 1
    filter_upwards [hn] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) hz)
  have hfull : (∫ z, Real.exp (-b*z) ∂G) = l := by
    have h := congrArg ENNReal.toReal hL
    rw [← ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall fun _ => (Real.exp_pos _).le),
      ENNReal.toReal_ofReal (integral_nonneg fun _ => (Real.exp_pos _).le),
      ENNReal.toReal_ofReal hl] at h
    exact h
  have hzero : ∀ᵐ z ∂G.restrict (Ioi (0 : ℝ))ᶜ, z = 0 := by
    filter_upwards [hn.filter_mono (ae_mono Measure.restrict_le_self),
      ae_restrict_mem (μ := G) measurableSet_Ioi.compl] with z hz hz'
    exact le_antisymm (le_of_not_gt hz') hz
  have hmass : G.restrict (Ioi (0 : ℝ))ᶜ univ = ENNReal.ofReal m := by
    rw [Measure.restrict_apply_univ, ← ha]
    apply measure_congr
    filter_upwards [hn] with z hz
    change (¬ 0 < z) = (z = 0)
    exact propext ⟨fun h => le_antisymm (le_of_not_gt h) hz,
      fun h => by rw [h]; exact lt_irrefl 0⟩
  have hcomp : (∫ z in (Ioi (0 : ℝ))ᶜ, Real.exp (-b*z) ∂G) = m := by
    rw [integral_congr_ae (hzero.mono fun z hz => by simp [hz] :
      (fun z => Real.exp (-b*z)) =ᵐ[G.restrict (Ioi (0 : ℝ))ᶜ] (fun _ => (1 : ℝ))),
      integral_const, Measure.real, hmass, ENNReal.toReal_ofReal hm, smul_eq_mul, mul_one]
  have h := integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) hi
  rw [hfull, hcomp] at h
  linarith
