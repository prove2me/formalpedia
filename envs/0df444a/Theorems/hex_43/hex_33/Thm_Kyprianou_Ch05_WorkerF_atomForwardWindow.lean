-- Prove2me | Theorems.hex_43.hex_33.Thm_Kyprianou_Ch05_WorkerF_atomForwardWindow
-- name    : Kyprianou.Ch05.WorkerF.atomForwardWindow
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:27:36.284649+00:00
-- url     : https://prove2.me/theorems/43339a77-e3d8-43bf-a963-42f933120a5c
-- title:
--   atomForwardWindow
-- statement:
--   Integrated supermultiplicative forward bound.
-- source:
--   Kyprianou (2006), Exercise 5.8, independent atom squeeze

import Mathlib
open MeasureTheory Filter Set
open scoped Topology ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.WorkerF.atomForwardWindow (p : ℝ → ℝ) (x h c : ℝ)
    (hx : 0 < x) (hh : 0 < h) (hc : 0 ≤ p x)
    (hSuper : ∀ a b : ℝ, 0 < a → 0 < b → p a * p b ≤ p (a+b))
    (hSmall : ∀ t ∈ Ioo (0 : ℝ) h, c ≤ p t)
    (hi : IntegrableOn p (Ioo x (x+h))) :
    h*c*p x ≤ ∫ t in Ioo x (x+h), p t  := by
  sorry
