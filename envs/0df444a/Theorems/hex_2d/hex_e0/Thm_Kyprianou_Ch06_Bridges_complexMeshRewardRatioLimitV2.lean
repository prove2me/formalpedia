-- Prove2me | Theorems.hex_2d.hex_e0.Thm_Kyprianou_Ch06_Bridges_complexMeshRewardRatioLimitV2
-- name    : Kyprianou.Ch06.Bridges.complexMeshRewardRatioLimitV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T23:27:22.193468+00:00
-- url     : https://prove2.me/theorems/2de0b4fd-412d-5586-92da-aee49c489ecb
-- title:
--   Complex geometric killed mesh reward identifies exponent ratio
-- statement:
--   A convergent geometric terminal reward with complex exponents and a strictly positive real part of the denominator exponent has the corresponding ratio of exponents.
-- source:
--   Kyprianou (2006), Theorem 6.16

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic
open Filter Set
open scoped Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.complexMeshRewardRatioLimitV2 (a b m : Complex) (hb : 0 < b.re)
    (U V : Real → Nat → Complex)
    (hU : ∀ h : Real, 0 < h → ∀ n : Nat, U h n = Complex.exp (-(h:Complex)*b)^n)
    (hV : ∀ h : Real, 0 < h → ∀ n : Nat, V h n =
      Complex.exp (-(h:Complex)*a)*Complex.exp (-(h:Complex)*b)^n)
    (hlim : Tendsto (fun h => ∑' n : Nat, (U h n-V h n))
      (nhdsWithin 0 (Ioi 0)) (nhds m)) : b*m = a := by
  sorry
