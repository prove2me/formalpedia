-- Prove2me | solution 1 for DerivativeChainContinuation.sixth10_polynomial_error_budgets
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-11-11T13:58:15.297207+00:00
-- url     : https://prove2.me/submissions/38f31db6-f0e6-4d8e-8216-0921ff0e91c3

import Mathlib
import Definitions.hex_b2.hex_b9.Def_DerivativeChainContinuation_Sixth10GraphCoefficientDefs
import Definitions.hex_c9.hex_ad.Def_DerivativeChainContinuation_Sixth10OneData
import Definitions.hex_56.hex_8a.Def_DerivativeChainContinuation_Sixth10ThreeData
import Definitions.hex_31.hex_c6.Def_DerivativeChainContinuation_Sixth10TwoData
import Definitions.hex_68.hex_b9.Def_DerivativeChainPrivate_foundations
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open Polynomial DerivativeChainPrivate MeasureTheory Set Filter
namespace DerivativeChainContinuation
end DerivativeChainContinuation
open DerivativeChainContinuation
open scoped Topology BigOperators


theorem solution (i : Fin 3) :
    (∑ k : Fin 30,|sixth10InverseCoefficients i k.succ.succ.succ| *
      ((2*k.val+3:ℕ):ℝ)*(5/3:ℝ)^(k.val+1))≤ sixth10PolynomialDelta i := by
  fin_cases i
  · change (∑ k : Fin 30,|sixth10OnePCoeffs k.succ.succ.succ| *((2*k.val+3:ℕ):ℝ)*(5/3:ℝ)^(k.val+1))≤(17/1000)
    let weights : Fin 30 → ℝ := ![(396155635553/35184372088832),(1116251949925/281474976710656),(252854116087/281474976710656),(43467885827/281474976710656),(2223089323/140737488355328),(70890771/70368744177664),(2159081/2199023255552),(78582103/281474976710656),(3469325/70368744177664),(1107769/281474976710656),(8095/8796093022208),(69039/140737488355328),(8657/70368744177664),(5279/281474976710656),(41/70368744177664),(195/281474976710656),(75/281474976710656),(17/281474976710656),(1/140737488355328),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656)]
    have ht (k : Fin 30) : |sixth10OnePCoeffs k.succ.succ.succ| *((2*k.val+3:ℕ):ℝ)*(5/3:ℝ)^(k.val+1)≤weights k := by
      fin_cases k <;> norm_num [Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,weights,sixth10OnePCoeffs]
    calc
      _≤∑ k : Fin 30,weights k := Finset.sum_le_sum (fun k _ => ht k)
      _≤(17/1000) := by norm_num [weights,Fin.sum_univ_succ]
  · change (∑ k : Fin 30,|sixth10TwoPCoeffs k.succ.succ.succ| *((2*k.val+3:ℕ):ℝ)*(5/3:ℝ)^(k.val+1))≤(13/200)
    let weights : Fin 30 → ℝ := ![(5784252723241/140737488355328),(2976479473537/281474976710656),(1660644717559/281474976710656),(490247786591/140737488355328),(130917509001/70368744177664),(66004022267/70368744177664),(129616513061/281474976710656),(62797389571/281474976710656),(15096756743/140737488355328),(14445441075/281474976710656),(3443575851/140737488355328),(818857753/70368744177664),(97187965/17592186044416),(737345623/281474976710656),(87338271/70368744177664),(82721059/140737488355328),(78327203/281474976710656),(18539769/140737488355328),(17553415/281474976710656),(8310569/281474976710656),(1967603/140737488355328),(1863759/281474976710656),(441449/140737488355328),(418347/281474976710656),(99139/140737488355328),(5875/17592186044416),(1393/8796093022208),(2643/35184372088832),(627/17592186044416),(4761/281474976710656)]
    have ht (k : Fin 30) : |sixth10TwoPCoeffs k.succ.succ.succ| *((2*k.val+3:ℕ):ℝ)*(5/3:ℝ)^(k.val+1)≤weights k := by
      fin_cases k <;> norm_num [Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,weights,sixth10TwoPCoeffs]
    calc
      _≤∑ k : Fin 30,weights k := Finset.sum_le_sum (fun k _ => ht k)
      _≤(13/200) := by norm_num [weights,Fin.sum_univ_succ]
  · change (∑ k : Fin 30,|sixth10ThreePCoeffs k.succ.succ.succ| *((2*k.val+3:ℕ):ℝ)*(5/3:ℝ)^(k.val+1))≤(41/500)
    let weights : Fin 30 → ℝ := ![(7368875265453/140737488355328),(4092731423461/281474976710656),(956749416823/140737488355328),(1023963459009/281474976710656),(528116214649/281474976710656),(263732525985/281474976710656),(129340150693/281474976710656),(62718807469/281474976710656),(15089818093/140737488355328),(14444333307/281474976710656),(6887410741/281474976710656),(3275569089/281474976710656),(388760517/70368744177664),(368675451/140737488355328),(10917289/8796093022208),(165441923/281474976710656),(78327129/281474976710656),(18539761/140737488355328),(8776707/140737488355328),(8310569/281474976710656),(1967603/140737488355328),(1863759/281474976710656),(441449/140737488355328),(418347/281474976710656),(99139/140737488355328),(5875/17592186044416),(1393/8796093022208),(2643/35184372088832),(627/17592186044416),(4761/281474976710656)]
    have ht (k : Fin 30) : |sixth10ThreePCoeffs k.succ.succ.succ| *((2*k.val+3:ℕ):ℝ)*(5/3:ℝ)^(k.val+1)≤weights k := by
      fin_cases k <;> norm_num [Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,weights,sixth10ThreePCoeffs]
    calc
      _≤∑ k : Fin 30,weights k := Finset.sum_le_sum (fun k _ => ht k)
      _≤(41/500) := by norm_num [weights,Fin.sum_univ_succ]
