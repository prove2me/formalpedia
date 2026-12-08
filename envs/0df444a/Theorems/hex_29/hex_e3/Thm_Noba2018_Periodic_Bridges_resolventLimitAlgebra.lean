-- Prove2me | Theorems.hex_29.hex_e3.Thm_Noba2018_Periodic_Bridges_resolventLimitAlgebra
-- name    : Noba2018.Periodic.Bridges.resolventLimitAlgebra
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:57:08.781463+00:00
-- url     : https://prove2.me/theorems/29e328c7-72d6-5aa8-9b32-feecd3845d1f
-- title:
--   Resolvent Limit Algebra
-- statement:
--   The exact stated estimate used to control the high-rate periodic resolvent and its zero-barrier limit.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Mathlib.Tactic
open Noba2018.Periodic AvramDividend.Classical MeasureTheory
open scoped NNReal
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.resolventLimitAlgebra {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q r : ℝ) (W V : ℝ → ℝ) (b x : ℝ) (hθ : phi L (q+r) ≠ 0)
    (hg : g L q r W b ≠ 0) :
    let θ := phi L (q+r)
    let A := W x+r*convolution W V b x-r*W b*Wbar V (x-b)-V (x-b)*g L q r W b/θ
    let B := r*(V (x-b)/θ^2-Wdouble V (x-b))
    let C := r*(V (x-b)/θ-Wbar V (x-b))
    let H := V (x-b)*Ztilt L q r W b-r*convolution W V b x
    profile L q r W V b x = r*A/(θ*g L q r W b)+B ∧
       A = W x-H+W b*C := by sorry
