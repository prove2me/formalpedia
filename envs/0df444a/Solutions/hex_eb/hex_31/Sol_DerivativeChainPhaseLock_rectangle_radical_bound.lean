-- Prove2me | solution 1 for DerivativeChainPhaseLock.rectangle_radical_bound
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-11-11T10:53:58.707755+00:00
-- url     : https://prove2.me/submissions/85c53b9f-4673-48ea-a2bc-659b73b8c130

import Mathlib
import Definitions.hex_cb.hex_92.Def_DerivativeChainAnalytic_RectangleCertificate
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
set_option maxHeartbeats 2000000
open scoped BigOperators
namespace DerivativeChainPhaseLock



theorem rectangleBernsteinWeights_pos (i : Fin 17) : 0 < rectangleBernsteinWeights i := by
  fin_cases i <;> norm_num [rectangleBernsteinWeights]

theorem rectangle_bernstein_identity (t : ℝ) :
    512*(9/40+(31/40)*t)^4-1088*(9/40+(31/40)*t)^2+720*(9/40+(31/40)*t)-81 =
      ∑ i : Fin 17, rectangleBernsteinWeights i*t^i.val*(1-t)^(16-i.val) := by
  norm_num [rectangleBernsteinWeights,Fin.sum_univ_succ]
  ring

theorem rectangle_polynomial_nonneg (b : ℝ) (hb : 9/40 ≤ b) (hb1 : b ≤ 1) :
    0 ≤ 512*b^4-1088*b^2+720*b-81 := by
  let t : ℝ := (40*b-9)/31
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have ht1 : t ≤ 1 := by dsimp [t]; linarith
  have he : 9/40+(31/40)*t=b := by dsimp [t]; ring
  rw [← he,rectangle_bernstein_identity]
  exact Finset.sum_nonneg fun i _ => mul_nonneg
    (mul_nonneg (rectangleBernsteinWeights_pos i).le (pow_nonneg ht _))
    (pow_nonneg (by linarith : 0 ≤ 1-t) _)



end DerivativeChainPhaseLock



set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped BigOperators
open DerivativeChainPhaseLock









theorem solution (x y b d : ℝ)
    (hx : 0 ≤ x) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hxy : x^2+y^2=1) (hbsq : b^2=x^2-y^2)
    (hdsq : d^2=(x-b)^2+y^2) : b+d ≤ 5/4 := by
  have hb1 : b ≤ 1 := by nlinarith [sq_nonneg y]
  have ht : 0 ≤ 2*b*x := by positivity
  have hst : (5/2)*b-9/16 ≤ 2*b*x := by
    by_cases hsmall : b ≤ 9/40
    · linarith
    · have hbig : 9/40 ≤ b := le_of_lt (lt_of_not_ge hsmall)
      have hp := _root_.DerivativeChainPhaseLock.rectangle_polynomial_nonneg b hbig hb1
      have hrel : 2*x^2=1+b^2 := by nlinarith only [hxy,hbsq]
      have hprod := congrArg (fun z : ℝ => b^2*z) hrel
      have hsq : ((5/2)*b-9/16)^2 ≤ (2*b*x)^2 := by
        nlinarith only [hp,hprod]
      exact (sq_le_sq₀ (by linarith : 0 ≤ (5/2)*b-9/16) ht).mp hsq
  have hs : d^2 ≤ (5/4-b)^2 := by nlinarith only [hxy,hdsq,hst]
  have hdle : d ≤ 5/4-b := (sq_le_sq₀ hd (by linarith)).mp hs
  linarith
