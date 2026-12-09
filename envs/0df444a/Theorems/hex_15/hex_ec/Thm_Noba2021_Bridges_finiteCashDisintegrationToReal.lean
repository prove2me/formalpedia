-- Prove2me | Theorems.hex_15.hex_ec.Thm_Noba2021_Bridges_finiteCashDisintegrationToReal
-- name    : Noba2021.Bridges.finiteCashDisintegrationToReal
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T17:21:44.019698+00:00
-- url     : https://prove2.me/theorems/15ec1e1f-e41a-5898-a214-2492a13fed4b
-- title:
--   Finite nonnegative cash disintegration in real expectation
-- statement:
--   Measurable nonnegative cash factors of finite discounted expectation are integrable upon conversion to real numbers, and the expectations agree.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem Noba2021.Bridges.finiteCashDisintegrationToReal {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (b : Ω → ℝ) (J : Ω → ℝ≥0∞) (V : ℝ≥0∞)
    (hb : Measurable b) (hJ : Measurable J)
    (hb₀ : ∀ ω, 0 ≤ b ω) (hJf : ∀ ω, J ω < ⊤)
    (hV : V < ⊤) (h : V = ∫⁻ ω, ENNReal.ofReal (b ω)*J ω ∂P) :
    Integrable (fun ω => b ω*(J ω).toReal) P ∧
      V.toReal = ∫ ω, b ω*(J ω).toReal ∂P := by sorry
