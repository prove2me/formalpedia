-- Prove2me | Theorems.hex_30.hex_64.Thm_Noba2018_Periodic_levyBernsteinWitness
-- name    : Noba2018.Periodic.levyBernsteinWitness
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T19:08:33.990514+00:00
-- url     : https://prove2.me/theorems/306478bd-767b-5ec0-9788-0e8bd6886b09
-- title:
--   Levy bernstein witness
-- statement:
--   Convert the exact Lévy density into a sigma-finite positive-frequency Bernstein representation.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_c3.hex_38.Def_KLP2012_Model
import Theorems.hex_0c.hex_e2.Thm_Noba2018_Periodic_bernsteinDensityIntegrable
import Theorems.hex_e1.hex_8e.Thm_Noba2018_Periodic_bernsteinDensityNoZeroAtom
import Theorems.hex_c5.hex_28.Thm_Noba2018_Periodic_bernsteinDensitySigmaFinite

open Noba2018.Periodic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

/-- Upgrade the existing Chapter 9 Bernstein density witness to the actual
integrable positive-frequency measure required for Tonelli. -/

theorem Noba2018.Periodic.levyBernsteinWitness (π : ℝ → ℝ) (hπ : ∀ x > 0, 0 ≤ π x)
    (hπcm : KLP2012.CompletelyMonotone π) (hπtail : IntegrableOn π (Ioi 1))
    (hB : ∃ η : Measure ℝ, η (Iio 0) = 0 ∧
      ∀ j > 0, π j = ∫ t in Ici (0 : ℝ), Real.exp (-j*t) ∂η) :
    ∃ η : Measure ℝ, SigmaFinite η ∧ (∀ᵐ t ∂η, 0 < t) ∧
      (∀ j > 0, Integrable (fun t : ℝ => Real.exp (-j*t)) η) ∧
      ∀ j > 0, π j = ∫ t, Real.exp (-j*t) ∂η := by sorry
