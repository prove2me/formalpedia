-- Prove2me | Theorems.hex_43.hex_78.Thm_Loeffen2008_Full_tempered_stable_density_completely_monotone
-- name    : Loeffen2008.Full.tempered_stable_density_completely_monotone
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T19:07:28.63205+00:00
-- url     : https://prove2.me/theorems/4378b2bf-21b1-54a5-8628-49200890e1e9
-- title:
--   Tempered stable Lévy density is completely monotone
-- statement:
--   Under l>0, beta>0 and -1≤alpha<2, the tempered stable density l*x^(-1-alpha)*exp(-beta*x) is smooth and completely monotone on the positive half-line.
-- source:
--   Loeffen (2008), Section 5; density family statement.

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem Loeffen2008.Full.tempered_stable_density_completely_monotone
    (l α β : ℝ) (hl : 0 < l) (hβ : 0 < β) (hα : -1 ≤ α) (hα2 : α < 2) :
    ContDiffOn ℝ ⊤ (fun x : ℝ => l * Real.rpow x (-1-α) * Real.exp (-β*x)) (Ioi 0) ∧
    ∀ (n : ℕ) (x : ℝ), 0 < x →
      0 ≤ (-1 : ℝ)^n * iteratedDerivWithin n
        (fun x : ℝ => l * Real.rpow x (-1-α) * Real.exp (-β*x)) (Ioi 0) x := by sorry
