-- Prove2me | Theorems.hex_27.hex_1b.Thm_Kyprianou_Ch05_WorkerF_atomRatioEventuallyBounds
-- name    : Kyprianou.Ch05.WorkerF.atomRatioEventuallyBounds
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T00:39:29.811998+00:00
-- url     : https://prove2.me/theorems/271b0cba-4fde-48a6-a0d3-c7a18cfcf69f
-- title:
--   atomRatioEventuallyBounds
-- statement:
--   Small positive windows bound the normalized creeping probability eventually in the width and level, using supermultiplicativity and the occupation identity.
-- source:
--   Kyprianou (2006), Exercise 5.8

import Theorems.hex_8a.hex_b2.Thm_Kyprianou_Ch05_WorkerF_atomWindowRatioBounds
import Theorems.hex_43.hex_33.Thm_Kyprianou_Ch05_WorkerF_atomForwardWindow
import Theorems.hex_1b.hex_e8.Thm_Kyprianou_Ch05_WorkerF_atomBackwardWindow
open MeasureTheory Filter Set
open scoped Topology
open Kyprianou.Ch05.WorkerF
set_option autoImplicit false

theorem Kyprianou.Ch05.WorkerF.atomRatioEventuallyBounds (p H : ℝ → ℝ) (d : ℝ)
    (hH : ∀ x, 0 ≤ x → 0 < H x)
    (hn : ∀ t, 0 < t → 0 ≤ p t)
    (hs : ∀ x y, 0 < x → 0 < y → p x*p y ≤ p (x+y))
    (hp : Tendsto p (nhdsWithin 0 (Ioi 0)) (nhds 1))
    (hi : ∀ x y, 0 < x → x < y → IntegrableOn p (Ioo x y))
    (hw : ∀ x y, 0 < x → x < y →
      (∫ t in Ioo x y, p t) = d*(H x-H y)) :
    ∀ᶠ c in nhdsWithin (1 : ℝ) (Iio 1),
      ∀ᶠ h in nhdsWithin (0 : ℝ) (Ioi 0), ∀ᶠ x in atTop,
        c*d*(H (x-h)/H x-1)/h ≤ p x/H x ∧
        p x/H x ≤ d*(1-H (x+h)/H x)/(h*c) := by
  sorry
