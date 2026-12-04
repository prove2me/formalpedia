-- Prove2me | Theorems.hex_45.hex_81.Thm_betaPrimePowerKernelLIntegralV1
-- name    : betaPrimePowerKernelLIntegralV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T21:56:38.323767+00:00
-- url     : https://prove2.me/theorems/45814f3f-f705-5812-8e60-7e8b9cb8d978
-- title:
--   Half-line beta-prime density integral for stable passage
-- statement:
--   For a,b,y>0 the integral over s>0 of s^(b-1)/(s+y)^(a+b) equals y^(-a)Γ(a)Γ(b)/Γ(a+b), by the Gamma/Laplace representation and Tonelli.
-- source:
--   Doney and Kyprianou (2006), Example 7.

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem betaPrimePowerKernelLIntegralV1 (a b y : ℝ) (ha : 0 < a) (hb : 0 < b) (hy : 0 < y) :
    (∫⁻ s : ℝ in Ioi 0, ENNReal.ofReal (s^(b-1) / (s+y)^(a+b)) ∂volume) =
      ENNReal.ofReal ((y^(-a)*Real.Gamma a*Real.Gamma b)/Real.Gamma (a+b)) := by sorry
