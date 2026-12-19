-- Prove2me | solution 1 for DerivativeChainPrefixLaws.scalar_area_superadd
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-11-11T10:54:00.957115+00:00
-- url     : https://prove2.me/submissions/f1bee0a2-5f12-4726-9efd-3d06d8b63618

import Mathlib
set_option autoImplicit false
namespace DerivativeChain
end DerivativeChain
namespace DerivativeChainContinuation
end DerivativeChainContinuation
namespace DerivativeChainFiniteHistory
end DerivativeChainFiniteHistory
namespace DerivativeChainPhaseLock
end DerivativeChainPhaseLock
namespace DerivativeChainPrefixLaws
end DerivativeChainPrefixLaws
namespace DerivativeChainPrivate
end DerivativeChainPrivate



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
open scoped BigOperators
open Matrix
open DerivativeChainPrefixLaws




theorem solution (a b c d e f : ℝ)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hd : 0 ≤ d) (hf : 0 ≤ f)
    (hA : 0 ≤ a*c-b^2) (hB : 0 ≤ d*f-e^2) :
    Real.sqrt (a*c-b^2)+Real.sqrt (d*f-e^2) ≤
      Real.sqrt ((a+d)*(c+f)-(b+e)^2) := by
  let x := Real.sqrt (a*c-b^2)
  let y := Real.sqrt (d*f-e^2)
  have hx : x^2=a*c-b^2 := Real.sq_sqrt hA
  have hy : y^2=d*f-e^2 := Real.sq_sqrt hB
  have hS : 0 ≤ a*f+c*d := add_nonneg (mul_nonneg ha hf) (mul_nonneg hc hd)
  have hid : (a*f+c*d)^2-(2*(b*e+x*y))^2 =
      (a*f-c*d)^2+4*(b*y-e*x)^2 := by
    calc
      _ = (a*f-c*d)^2+4*((a*c)*(d*f)-(b*e+x*y)^2) := by ring
      _ = _ := by rw [show a*c=b^2+x^2 by nlinarith,show d*f=e^2+y^2 by nlinarith]; ring
  have hgap : 0 ≤ (a*f+c*d)^2-(2*(b*e+x*y))^2 := by rw [hid]; positivity
  have hcross := le_of_sq_le_sq (sub_nonneg.mp hgap) hS
  have hbound : (x+y)^2 ≤ (a+d)*(c+f)-(b+e)^2 := by nlinarith
  exact Real.le_sqrt_of_sq_le hbound
