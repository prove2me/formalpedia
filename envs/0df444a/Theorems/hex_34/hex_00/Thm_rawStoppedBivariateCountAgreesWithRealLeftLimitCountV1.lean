-- Prove2me | Theorems.hex_34.hex_00.Thm_rawStoppedBivariateCountAgreesWithRealLeftLimitCountV1
-- name    : rawStoppedBivariateCountAgreesWithRealLeftLimitCountV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T23:47:03.28956+00:00
-- url     : https://prove2.me/theorems/34003969-45bc-5215-97ee-4036cd0ed706
-- title:
--   Intrinsic stopped bivariate counts equal the real positive-height jump counts
-- statement:
--   For two nonnegative increasing real coordinates starting at zero, the raw stopped WithTop count of selected positive-height jumps equals the real left-limit jump count at exactly the same surviving labels.
-- source:
--   Kyprianou (2006), Chapter 7, Exercise 7.5

import Mathlib.Topology.Order.LeftRightLim
import Mathlib.Data.NNReal.Basic
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology Classical
set_option autoImplicit false

theorem rawStoppedBivariateCountAgreesWithRealLeftLimitCountV1
    (X Y : NNReal → ℝ) (D : WithTop NNReal)
    (hX0 : X 0 = 0) (hY0 : Y 0 = 0) (hX : Monotone X) (hY : Monotone Y)
    (Xl Yl : NNReal → ℝ)
    (hL : ∀ s : NNReal, 0 < s →
      Tendsto X (𝓝[<] s) (𝓝 (Xl s)) ∧ Tendsto Y (𝓝[<] s) (𝓝 (Yl s)))
    (h : NNReal) (At : Set NNReal) (Ah : Set ℝ)
    (hsup : ∀ (f : NNReal → NNReal) (y s : NNReal), 0 < s →
      (s:WithTop NNReal) < D → Tendsto f (𝓝[<] s) (𝓝 y) →
      Monotone f →
      (⨆ r : NNReal, if r < s then
        (if (r:WithTop NNReal) < D then (f r:WithTop NNReal) else ⊤)
        else ⊥) = (y:WithTop NNReal)) :
    let p (s : NNReal) : WithTop NNReal × WithTop NNReal :=
      if (s:WithTop NNReal) < D then ((X s).toNNReal,(Y s).toNNReal) else (⊤,⊤)
    let xl (s : NNReal) := ⨆ r : NNReal, if r < s then (p r).1 else ⊥
    let yl (s : NNReal) := ⨆ r : NNReal, if r < s then (p r).2 else ⊥
    (∑' s : NNReal, if 0 < s ∧ s ≤ h ∧ (p s).1 ≠ ⊤ ∧ (p s).2 ≠ ⊤ ∧ xl s ≠ ⊤ ∧ yl s ≠ ⊤ ∧
        (p s).1.untopD 0 - (xl s).untopD 0 ∈ At ∧
        ((p s).2.untopD 0 - (yl s).untopD 0:NNReal) ∈
          (fun u : NNReal => (u:ℝ)) ⁻¹' Ah then (1:ENNReal) else 0) =
      ∑' s : NNReal, if 0 < s ∧ s ≤ h ∧ (s:WithTop NNReal) < D ∧
        X s-Xl s ∈ (fun u : NNReal => (u:ℝ)) '' At ∧
        Y s-Yl s ∈ Ah then (1:ENNReal) else 0 := by sorry
