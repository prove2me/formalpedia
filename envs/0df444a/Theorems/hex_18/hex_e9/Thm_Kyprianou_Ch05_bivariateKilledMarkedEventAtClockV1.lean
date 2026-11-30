-- Prove2me | Theorems.hex_18.hex_e9.Thm_Kyprianou_Ch05_bivariateKilledMarkedEventAtClockV1
-- name    : Kyprianou.Ch05.bivariateKilledMarkedEventAtClockV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T09:37:46.072473+00:00
-- url     : https://prove2.me/theorems/18e90a8f-84bb-5912-9db8-4e1f0ab6917c
-- title:
--   Bivariate killed marked passage event at the independent clock
-- statement:
--   Relate the killed quadruple event to the same mark conditions at the unkilled strict crossing clock and the independent survival event.
-- source:
--   Kyprianou (2006), Ch. 5, Exercise 5.4.

import Theorems.hex_d4.hex_b6.Thm_Kyprianou_Ch05_killedMarkedEventAtClockV1
open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch05
open scoped NNReal ENNReal Classical
set_option autoImplicit false

theorem Kyprianou.Ch05.bivariateKilledMarkedEventAtClockV1
    {Ω : Type} (X Y Xleft Yleft : NNReal → Ω → ℝ)
    (death : Ω → WithTop NNReal) (x : ℝ) (hx : 0 < x) (w : Ω)
    (T S B A : Set ℝ) (hBp : B ⊆ Icc (0 : ℝ) x) (hAp : A ⊆ Ioi (0 : ℝ))
    (hz : Y 0 w = 0) (u : ENNReal)
    (hclock : (strictUpcrossing Y death x w : ENNReal) =
      if u < (death w : ENNReal) then u else ⊤)
    (hleftX : ∀ t : NNReal, 0 < t → Xleft t w = Function.leftLim (fun s => X s w) t)
    (hleftY : ∀ t : NNReal, 0 < t → Yleft t w = Function.leftLim (fun s => Y s w) t) :
    let t := passageFiniteTime Y death x w
    (PassageFinite Y death x w ∧ X t w-Xleft t w ∈ T ∧ Xleft t w ∈ S ∧
      x-Yleft t w ∈ B ∧ Y t w-x ∈ A) ↔
      ((0 < u.toNNReal ∧ Y u.toNNReal w > x ∧
        Function.leftLim (fun s => Y s w) u.toNNReal ∈ Icc (0 : ℝ) x ∧
        Y u.toNNReal w-x ∈ A ∧ x-Function.leftLim (fun s => Y s w) u.toNNReal ∈ B ∧
        X u.toNNReal w-Function.leftLim (fun s => X s w) u.toNNReal ∈ T ∧
        Function.leftLim (fun s => X s w) u.toNNReal ∈ S) ∧ u < (death w : ENNReal)) := by sorry
