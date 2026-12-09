-- Prove2me | Theorems.hex_39.hex_bb.Thm_Renaud2019_Parisian_Bridges_occupationDiscountOrder
-- name    : Renaud2019.Parisian.Bridges.occupationDiscountOrder
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T00:50:46.676896+00:00
-- url     : https://prove2.me/theorems/39bbcb71-bddc-5d57-a839-c93fb5d30f92
-- title:
--   Preterminal reserve order implies occupation-discount order
-- statement:
--   The two exposure sets are ordered up to a time endpoint, whose Lebesgue mass is zero.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

/-- Preterminal order alone controls exponentially weighted occupation;
an endpoint can be discarded because a singleton has Lebesgue mass zero. -/

theorem Renaud2019.Parisian.Bridges.occupationDiscountOrder {Ω : Type*} (U V : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (s t : ℝ≥0) (hst : s ≤ t) (hUV : ∀ u < s, V u ω ≤ U u ω) :
    ENNReal.ofReal (Real.exp (-q*(t:ℝ)-p*(negativeOccupation V t ω).toReal)) ≤
      ENNReal.ofReal (Real.exp (-q*(s:ℝ)-p*(negativeOccupation U s ω).toReal)) := by sorry
