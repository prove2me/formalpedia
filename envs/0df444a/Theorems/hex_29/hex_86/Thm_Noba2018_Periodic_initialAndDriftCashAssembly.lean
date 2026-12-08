-- Prove2me | Theorems.hex_29.hex_86.Thm_Noba2018_Periodic_initialAndDriftCashAssembly
-- name    : Noba2018.Periodic.initialAndDriftCashAssembly
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:38:13.326577+00:00
-- url     : https://prove2.me/theorems/298654a0-ca44-55cc-8c8e-43ba4eba02f5
-- title:
--   Separate initial capital and earned drift in the discounted payment sum
-- statement:
--   Regroup the first dividend into capital and earned drift, and then sum and integrate the nonnegative pieces.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Ring

open MeasureTheory
open scoped ENNReal
noncomputable section
set_option autoImplicit false

theorem Noba2018.Periodic.initialAndDriftCashAssembly {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (T B : ℕ → Ω → ℝ) (q r c x : ℝ)
    (hq : 0 < q) (hr : 0 < r) (hc : 0 ≤ c) (hx : 0 ≤ x)
    (hT0 : Measurable (T 0)) (hB : ∀ n ω, B n ω ≤ T n ω)
    (h0 : (∫⁻ ω, ENNReal.ofReal (Real.exp (-q*T 0 ω)) ∂P) =
      ENNReal.ofReal (r/(q+r)))
    (hG : (∫⁻ ω, ∑' n : ℕ, ENNReal.ofReal
      (Real.exp (-q*T n ω)*(T n ω-B n ω)) ∂P) =
      ENNReal.ofReal (r/(q+r)/q)) :
    (∫⁻ ω, ∑' n : ℕ, ENNReal.ofReal (Real.exp (-q*T n ω)*
      ((if n=0 then x else 0)+c*(T n ω-B n ω))) ∂P) =
      ENNReal.ofReal (r/(q+r)*(x+c/q)) := by sorry
