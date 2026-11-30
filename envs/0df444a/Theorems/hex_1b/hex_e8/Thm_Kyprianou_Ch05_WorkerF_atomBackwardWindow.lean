-- Prove2me | Theorems.hex_1b.hex_e8.Thm_Kyprianou_Ch05_WorkerF_atomBackwardWindow
-- name    : Kyprianou.Ch05.WorkerF.atomBackwardWindow
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:27:29.919021+00:00
-- url     : https://prove2.me/theorems/1be8d1da-e728-5683-9e36-f5b17c7094b9
-- title:
--   atomBackwardWindow
-- statement:
--   Integrated supermultiplicative backward bound.
-- source:
--   Kyprianou (2006), Exercise 5.8, independent atom squeeze

import Mathlib
open MeasureTheory Filter Set
open scoped Topology ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.WorkerF.atomBackwardWindow (p : ℝ → ℝ) (x h c : ℝ)
    (hx : h < x) (hh : 0 < h) (hn : ∀ t, 0 < t → 0 ≤ p t)
    (hSuper : ∀ a b : ℝ, 0 < a → 0 < b → p a * p b ≤ p (a+b))
    (hSmall : ∀ t ∈ Ioo (0 : ℝ) h, c ≤ p t)
    (hi : IntegrableOn p (Ioo (x-h) x)) :
    c*(∫ t in Ioo (x-h) x, p t) ≤ h*p x  := by
  sorry
