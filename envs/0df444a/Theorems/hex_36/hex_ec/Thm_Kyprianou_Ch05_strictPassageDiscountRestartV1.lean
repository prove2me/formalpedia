-- Prove2me | Theorems.hex_36.hex_ec.Thm_Kyprianou_Ch05_strictPassageDiscountRestartV1
-- name    : Kyprianou.Ch05.strictPassageDiscountRestartV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T18:41:52.797131+00:00
-- url     : https://prove2.me/theorems/36ec8097-1516-4c4e-8307-6e187ba0096a
-- title:
--   strictPassageDiscountRestartV1
-- statement:
--   A discounted exact hit above a stopped position factors into the discount up to the stopping time and the discounted exact hit of the remaining gap.
-- source:
--   Kyprianou (2006), Chapter 5, Lemmas 5.10–5.11

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Set Topology Kyprianou.Ch05
open scoped Classical Topology

theorem Kyprianou.Ch05.strictPassageDiscountRestartV1
    (f : NNReal → ℝ) (hf : StrictMono f) (hz : f 0 = 0)
    (hrc : ∀ t, ContinuousWithinAt f (Ici t) t)
    (r : NNReal) (x eta : ℝ) (hx : 0 < x) (hr : f r < x)
    (T : ℝ × (NNReal → ℝ) → ENNReal)
    (hT : ∀ x f, 0 < x → Monotone f → f 0 = 0 →
      T (x,f) = sInf ((fun t : NNReal => (t : ENNReal)) ''
        {t : NNReal | 0 < t ∧ x < f t}))
    (E : (NNReal → ℝ) × NNReal → ℝ)
    (hE : ∀ f : NNReal → ℝ, (∀ t, ContinuousWithinAt f (Ici t) t) → ∀ t, E (f,t) = f t)
    (K : ℝ × (NNReal → ℝ) → ENNReal)
    (hK : ∀ x f, K (x,f) = if 0 < x ∧ T (x,f) ≠ ⊤ ∧ E (f,(T (x,f)).toNNReal) = x
      then ENNReal.ofReal (Real.exp (-eta*(T (x,f)).toReal)) else 0) :
    K (x,f) = ENNReal.ofReal (Real.exp (-eta*(r : ℝ))) *
      K (x-f r,fun u => f (r+u)-f r) := by sorry
