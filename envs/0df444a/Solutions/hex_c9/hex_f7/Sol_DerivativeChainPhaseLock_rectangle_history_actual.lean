-- Prove2me | solution 1 for DerivativeChainPhaseLock.rectangle_history_actual
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-11-11T10:53:57.663885+00:00
-- url     : https://prove2.me/submissions/4727a62d-6456-4870-93c8-ee6a6bc7f8e6

import Mathlib
import Definitions.hex_d2.hex_23.Def_DerivativeChainAnalytic_RectangleGeometry
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations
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
open Polynomial DerivativeChainPrivate
namespace DerivativeChainPhaseLock





theorem rectangle_polynomial (x y b : ℝ) (hb : b^2=x^2-y^2) :
    fromRoots (rectangleRoots x y) =
      X^4-C (2*(b:ℂ)^2)*X^2+C (((x:ℂ)^2+(y:ℂ)^2)^2) := by
  have hprod (A B : ℂ) : fromRoots ![A+B,A-B,-A+B,-A-B] =
      X^4-C (2*(A^2+B^2))*X^2+C ((A^2-B^2)^2) := by
    simp [fromRoots,Fin.prod_univ_succ,map_add,map_sub,map_neg,map_mul,map_pow,Polynomial.C_ofNat]
    ring
  have hbc : (x:ℂ)^2-(y:ℂ)^2=(b:ℂ)^2 := by exact_mod_cast hb.symm
  have hB : ((y:ℂ)*Complex.I)^2=-(y:ℂ)^2 := by rw [mul_pow,Complex.I_sq]; ring
  have hbcadd : (x:ℂ)^2 + -(y:ℂ)^2=(b:ℂ)^2 := by
    simpa only [sub_eq_add_neg] using hbc
  simpa only [rectangleRoots,hB,sub_neg_eq_add,hbcadd] using
    hprod (x:ℂ) ((y:ℂ)*Complex.I)

theorem rectangle_row_one (x y b : ℝ) (hb : b^2=x^2-y^2) :
    row (rectangleRoots x y) 1 = C (24:ℂ)*X := by
  have hc : (derivative^[3]) (C (((x:ℂ)^2+(y:ℂ)^2)^2) : Polynomial ℂ)=0 :=
    iterate_derivative_C (by norm_num)
  rw [row,rectangle_polynomial x y b hb,iterate_map_add,iterate_map_sub,hc,add_zero,
    iterate_derivative_C_mul,iterate_derivative_X_pow_eq_C_mul,
    iterate_derivative_X_pow_eq_C_mul]
  norm_num [Nat.descFactorial,Polynomial.C_ofNat,map_mul,map_pow] <;> ring

theorem rectangle_row_two (x y b : ℝ) (hb : b^2=x^2-y^2) :
    row (rectangleRoots x y) 2 = C (12:ℂ)*X^2-C (4*(b:ℂ)^2) := by
  have hc : (derivative^[2]) (C (((x:ℂ)^2+(y:ℂ)^2)^2) : Polynomial ℂ)=0 :=
    iterate_derivative_C (by norm_num)
  rw [row,rectangle_polynomial x y b hb,iterate_map_add,iterate_map_sub,hc,add_zero,
    iterate_derivative_C_mul,iterate_derivative_X_pow_eq_C_mul,
    iterate_derivative_X_pow_eq_C_mul]
  norm_num [Nat.descFactorial,Polynomial.C_ofNat,map_mul,map_pow] <;> ring

theorem rectangle_row_three (x y b : ℝ) (hb : b^2=x^2-y^2) :
    row (rectangleRoots x y) 3 = C (4:ℂ)*X^3-C (4*(b:ℂ)^2)*X := by
  have hc : (derivative^[1]) (C (((x:ℂ)^2+(y:ℂ)^2)^2) : Polynomial ℂ)=0 :=
    iterate_derivative_C (by norm_num)
  rw [row,rectangle_polynomial x y b hb,iterate_map_add,iterate_map_sub,hc,add_zero,
    iterate_derivative_C_mul,iterate_derivative_X_pow_eq_C_mul,
    iterate_derivative_X_pow_eq_C_mul]
  norm_num [Nat.descFactorial,Polynomial.C_ofNat,map_mul,map_pow] <;> ring

theorem rectangle_history_start (x y b : ℝ) (k : Fin 4) :
    rectangleHistory x y b k 0=0 := by fin_cases k <;> rfl

theorem rectangle_history_endpoint (x y b : ℝ) (k : Fin 4) :
    rectangleHistory x y b k 3=rectangleRoots x y k := by fin_cases k <;> rfl



end DerivativeChainPhaseLock



set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped BigOperators
open Polynomial DerivativeChainPrivate
open DerivativeChainPhaseLock

















theorem solution (x y b : ℝ) (hb : b^2=x^2-y^2) (k : Fin 4) :
    _root_.DerivativeChainPrivate.IsChain (_root_.DerivativeChainPhaseLock.rectangleRoots x y) (_root_.DerivativeChainPhaseLock.rectangleHistory x y b k) := by
  intro i
  fin_cases i
  · change (_root_.DerivativeChainPrivate.row (_root_.DerivativeChainPhaseLock.rectangleRoots x y) 1).eval (_root_.DerivativeChainPhaseLock.rectangleHistory x y b k 0)=0
    rw [_root_.DerivativeChainPhaseLock.rectangle_row_one x y b hb,_root_.DerivativeChainPhaseLock.rectangle_history_start]
    simp
  · change (_root_.DerivativeChainPrivate.row (_root_.DerivativeChainPhaseLock.rectangleRoots x y) 2).eval (_root_.DerivativeChainPhaseLock.rectangleHistory x y b k 1)=0
    rw [_root_.DerivativeChainPhaseLock.rectangle_row_two x y b hb]
    let q : ℝ := b/Real.sqrt 3
    have hq : q^2=b^2/3 := by
      dsimp [q]
      rw [div_pow,Real.sq_sqrt (by norm_num : 0 ≤ (3:ℝ))]
    have he (r : ℝ) (hr : r^2=b^2/3) :
        (C (12:ℂ)*X^2-C (4*(b:ℂ)^2)).eval (r:ℂ)=0 := by
      have hc : (r:ℂ)^2=(b:ℂ)^2/3 := by exact_mod_cast hr
      simp only [eval_sub,eval_mul,eval_C,eval_pow,eval_X]
      rw [hc]
      ring
    fin_cases k
    · simpa [_root_.DerivativeChainPhaseLock.rectangleHistory,q] using he q hq
    · simpa [_root_.DerivativeChainPhaseLock.rectangleHistory,q] using he q hq
    · simpa [_root_.DerivativeChainPhaseLock.rectangleHistory,q] using he (-q) (by simpa only [neg_sq] using hq)
    · simpa [_root_.DerivativeChainPhaseLock.rectangleHistory,q] using he (-q) (by simpa only [neg_sq] using hq)
  · change (_root_.DerivativeChainPrivate.row (_root_.DerivativeChainPhaseLock.rectangleRoots x y) 3).eval (_root_.DerivativeChainPhaseLock.rectangleHistory x y b k 2)=0
    rw [_root_.DerivativeChainPhaseLock.rectangle_row_three x y b hb]
    fin_cases k <;> simp [_root_.DerivativeChainPhaseLock.rectangleHistory] <;> ring
  · change (_root_.DerivativeChainPrivate.row (_root_.DerivativeChainPhaseLock.rectangleRoots x y) 4).eval (_root_.DerivativeChainPhaseLock.rectangleHistory x y b k 3)=0
    rw [_root_.DerivativeChainPhaseLock.rectangle_history_endpoint]
    simp only [_root_.DerivativeChainPrivate.row,Nat.sub_self,Function.iterate_zero_apply,_root_.DerivativeChainPrivate.fromRoots,eval_prod,
      eval_sub,eval_X,eval_C]
    exact Finset.prod_eq_zero (Finset.mem_univ k) (sub_self _)
