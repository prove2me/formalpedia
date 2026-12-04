-- Prove2me | Theorems.hex_2d.hex_22.Thm_PiPower_extendedExponent_eq_one_add_orbit_limsup
-- name    : PiPower.extendedExponent_eq_one_add_orbit_limsup
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T08:33:30.305988+00:00
-- url     : https://prove2.me/theorems/2d225406-75b3-584f-b151-1184cc5bd618
-- title:
--   The orbit formula for the extended restricted exponent
-- statement:
--   For irrational $x$ and integer $b\ge2$, let $\|y\|$ be the distance from $y$ to the nearest integer. In the extended real line the restricted exponent satisfies $$\mu_b(x)=1+\limsup_{n\to\infty}\frac{-\log\|b^nx\|}{n\log b}.$$ This includes the case of an infinite exponent.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/ResearchPiOrbitLog.lean#L107-L140

import Mathlib
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
open Filter
open scoped Topology BigOperators
open PiNormality PiPower

theorem PiPower.extendedExponent_eq_one_add_orbit_limsup {x : ℝ} (hx : Irrational x)
    (b : ℕ) (hb : 2 ≤ b) :
    extendedExponent b x =
    1 + limsup (fun n : ℕ => ((-Real.log (nearestIntegerDistance ((b:ℝ)^n*x)) /
      ((n:ℝ)*Real.log b) : ℝ) : EReal)) atTop := by sorry
