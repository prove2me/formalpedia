-- Prove2me | solution 1 for OAI.SevenEighths.CubicDyadicDecay.decay_le_low
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T23:00:22.726193+00:00
-- url     : https://prove2.me/submissions/02ca26c3-96dc-437d-8235-c3603b6fffb9

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Definitions.hex_62.hex_2e.Def_OAI_NumberTheory_DirichletL_CubicDyadicDecay
import Theorems.hex_dd.hex_00.Thm_OAI_SevenEighths_CubicDyadicDecay_dyadic_rpow

set_option autoImplicit false
open OAI
open OAI.SevenEighths OAI.SevenEighths.CubicDyadicDecay
open scoped BigOperators
noncomputable section
namespace OAI.SevenEighths.CubicDyadicDecay
theorem _root_.solution (t α : ℝ) (ht : 0 < t) (j : ℕ) :
    ((2 : ℝ)^j)^α / (1 + t * (2 : ℝ)^j)^3 ≤ ((2 : ℝ)^α)^j := by
  rw [← dyadic_rpow]
  exact div_le_self (by positivity) (one_le_pow₀ (by
    have : 0 ≤ t * (2 : ℝ)^j := by positivity
    linarith))
end OAI.SevenEighths.CubicDyadicDecay
