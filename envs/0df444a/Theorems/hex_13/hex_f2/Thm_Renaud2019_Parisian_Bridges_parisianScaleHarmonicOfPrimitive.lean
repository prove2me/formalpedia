-- Prove2me | Theorems.hex_13.hex_f2.Thm_Renaud2019_Parisian_Bridges_parisianScaleHarmonicOfPrimitive
-- name    : Renaud2019.Parisian.Bridges.parisianScaleHarmonicOfPrimitive
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T23:59:13.673262+00:00
-- url     : https://prove2.me/theorems/13f2b79c-5bcc-581e-a040-56a1dcd81faa
-- title:
--   Positive-reserve Parisian scale harmonicity
-- statement:
--   Linearity of the generator and the scaled-exponential eigenfunction cancel the primitive and convolution forcing terms, proving integrability and ordinary-discount harmonicity above zero.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_40.hex_89.Thm_Noba2018_Periodic_Bridges_discountedGeneratorLinearCombination
import Theorems.hex_85.hex_33.Thm_Noba2018_Periodic_Bridges_causalScaleConvolutionRegularity
import Theorems.hex_ac.hex_69.Thm_Noba2018_Periodic_Bridges_generatorIntegrableOfPositiveSmoothness
import Theorems.hex_36.hex_73.Thm_Noba2018_Periodic_Bridges_scalePrimitiveCausal
import Theorems.hex_49.hex_d9.Thm_Noba2018_Periodic_Bridges_scalePrimitiveDerivatives
import Theorems.hex_e6.hex_51.Thm_AvramDividend_Classical_generator_exp_eq_psi
import Theorems.hex_10.hex_f6.Thm_AvramDividend_Classical_levyWeight_integrable
import Theorems.hex_4f.hex_44.Thm_AvramDividend_Classical_levy_exponential_generatorIntegrable_of_moment
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open Renaud2019.Parisian
open scoped NNReal ENNReal Interval Topology
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.parisianScaleHarmonicOfPrimitive {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (L : SpectrallyNegativeLevy P 𝓕) (p q : ℝ) (W : ℝ → ℝ)
    (hW : IsScaleFunction L q W) (hWC : ContDiffOn ℝ 1 W (Ioi 0)) :
    let θ := phi L (p+q)
    let E (y : ℝ) := Real.exp (θ*y)
    let U := Noba2018.Periodic.Wbar W
    let C (x : ℝ) := ∫ u in Ioo (0 : ℝ) x, E u*U (x-u)
    let Z := parisianScale L p q W
    0 ≤ θ → L.ψ θ = p+q →
    (∀ y : ℝ, Z y = E y-p*(U y+θ*C y)) →
    (∀ y > 0, Noba2018.Periodic.discountedGenerator L q U y = 1) →
    (∀ y > 0, Noba2018.Periodic.discountedGenerator L q C y = ∫ u in Ioo (0 : ℝ) y, E u) →
    ∀ x > 0, L.GeneratorIntegrable Z x ∧ L.generator Z x - q*Z x = 0 := by sorry
