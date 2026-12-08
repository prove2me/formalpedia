-- Prove2me | solution 1 for Noba2018.Periodic.Bridges.classicalCandidateGeneratorBelow
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T20:42:13.36442+00:00
-- url     : https://prove2.me/submissions/5ff7a8de-a415-47f9-bf57-7ae99e40a780

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_a1.hex_0d.Thm_Noba2018_Periodic_Bridges_discountedGeneratorOfEqOnLeft
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical Noba2018.Periodic
open scoped NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q : ℝ) (W : ℝ → ℝ) (hW0 : ∀ t < 0, W t = 0)
    (hW : ContDiffOn ℝ 2 W (Ioi 0)) (hV : ContDiffOn ℝ 2 (vcstar W) (Ioi 0))
    (d : ℝ) (hdFit : scaleDeriv W (classicalBarrier W) = (d : EReal))
    (hH : ∀ x > 0, L.GeneratorIntegrable W x ∧ discountedGenerator L q W x = 0)
    (x : ℝ) (hx : 0 < x) (hxc : x ≤ classicalBarrier W) :
    L.GeneratorIntegrable (vcstar W) x ∧ discountedGenerator L q (vcstar W) x = 0 := by
  let c := classicalBarrier W
  let w := vcstar W
  let g (t : ℝ) := d⁻¹*W t
  have hwg : EqOn w g (Iic x) := by
    intro t ht
    change barrierValue W c t = d⁻¹*W t
    by_cases h : t < 0
    · simp [barrierValue,h,hW0 _ h]
    · rw [barrierValue,if_neg h,if_pos (le_trans ht hxc),hdFit]
      simp [divE,div_eq_mul_inv,mul_comm]
  have hw2 := hV.contDiffAt (Ioi_mem_nhds hx)
  have hg2 : ContDiffAt ℝ 2 g x := contDiffAt_const.mul (hW.contDiffAt (Ioi_mem_nhds hx))
  obtain ⟨hi,hg⟩ := Noba2018.Periodic.Bridges.discountedGeneratorOfEqOnLeft L q x w g hwg hw2 hg2
  obtain ⟨hwI,hwH⟩ := hH x hx
  have hJ : SpectrallyNegativeLevy.generatorIntegrand g x =
      fun z => d⁻¹*SpectrallyNegativeLevy.generatorIntegrand W x z := by
    funext z
    dsimp [g,SpectrallyNegativeLevy.generatorIntegrand]
    rw [deriv_const_mul_field]
    ring
  have hgI : L.GeneratorIntegrable g x := by
    unfold SpectrallyNegativeLevy.GeneratorIntegrable
    rw [hJ]
    exact hwI.const_mul _
  refine ⟨hi.mpr hgI,?_⟩
  rw [hg]
  unfold discountedGenerator SpectrallyNegativeLevy.generator at *
  rw [hJ,integral_const_mul]
  dsimp [g]
  rw [iteratedDeriv_const_mul_field,deriv_const_mul_field]
  calc
    _ = d⁻¹ * (L.σ^2/2 * iteratedDeriv 2 W x + L.c * deriv W x +
        (∫ y in Iio (0:ℝ), SpectrallyNegativeLevy.generatorIntegrand W x y ∂L.ν) - q*W x) := by ring
    _ = 0 := by rw [hwH,mul_zero]
