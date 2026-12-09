-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.generatorThroughBarrierOfScaleHarmonic
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:58:25.421145+00:00
-- url     : https://prove2.me/submissions/5c80d250-a004-4af8-b3ab-2c74faffbc17

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring
import Theorems.hex_9f.hex_96.Thm_AvramDividend_Classical_levy_generator_const_mul

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (p q : ℝ) (W : ℝ → ℝ)
    (b x : ℝ) (hx : 0 < x) (hxb : x ≤ b)
    (hjets : x = b →
      deriv (barrierProfile L p q W b) x =
        deriv (fun y => parisianScale L p q W y / parisianDeriv L p q W b) x ∧
      iteratedDeriv 2 (barrierProfile L p q W b) x =
        iteratedDeriv 2 (fun y => parisianScale L p q W y / parisianDeriv L p q W b) x)
    (hZ : L.generator (parisianScale L p q W) x = q*parisianScale L p q W x) :
    killedGenerator L p q (barrierProfile L p q W b) x = 0 := by
  let Z := parisianScale L p q W
  let g := parisianDeriv L p q W
  let f := barrierProfile L p q W b
  let j : ℝ → ℝ := fun y => Z y / g b
  have H (h : x < b) : deriv f x = deriv j x ∧ iteratedDeriv 2 f x = iteratedDeriv 2 j x := by
    have he (y : ℝ) (hy : y < b) : f =ᶠ[𝓝 y] j := by
      filter_upwards [Iio_mem_nhds hy] with z hz
      exact if_pos (le_of_lt hz)
    have he' : deriv f =ᶠ[𝓝 x] deriv j := by
      filter_upwards [Iio_mem_nhds h] with y hy
      exact (he y hy).deriv_eq
    refine ⟨(he x h).deriv_eq, ?_⟩
    simpa only [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_zero] using he'.deriv_eq
  obtain ⟨hd,hdd⟩ := hxb.lt_or_eq.elim H hjets
  have hfx : f x = j x := if_pos hxb
  have hj :
      (∫ y in Iio (0 : ℝ), SpectrallyNegativeLevy.generatorIntegrand f x y ∂L.ν) =
      ∫ y in Iio (0 : ℝ), SpectrallyNegativeLevy.generatorIntegrand j x y ∂L.ν := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := L.ν) measurableSet_Iio] with y hy
    have hfy : f (x+y) = j (x+y) := if_pos
      ((add_lt_of_neg_right x (mem_Iio.mp hy)).le.trans hxb)
    simp only [SpectrallyNegativeLevy.generatorIntegrand, hd, hfx, hfy]
  have hg : L.generator f x = L.generator j x := by
    unfold SpectrallyNegativeLevy.generator
    rw [hd, hdd, hj]
  have hj' : j = fun y => (g b)⁻¹ * Z y := by
    funext y
    simp only [j, div_eq_mul_inv, mul_comm]
  change killedGenerator L p q f x = 0
  rw [killedGenerator, if_neg hx.ne', if_neg (not_lt.mpr hx.le), add_zero,
      hg, hfx, hj', levy_generator_const_mul]
  change (g b)⁻¹ * L.generator Z x - q*((g b)⁻¹*Z x) = 0
  rw [show L.generator Z x = q*Z x from hZ]
  ring
