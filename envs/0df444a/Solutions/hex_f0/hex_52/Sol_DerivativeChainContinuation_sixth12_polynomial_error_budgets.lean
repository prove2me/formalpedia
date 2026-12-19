-- Prove2me | solution 1 for DerivativeChainContinuation.sixth12_polynomial_error_budgets
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-11-11T14:08:45.785194+00:00
-- url     : https://prove2.me/submissions/2a450ade-a992-4a87-805b-fe8dbb89725b

import Mathlib
import Definitions.hex_c3.hex_64.Def_DerivativeChainContinuation_Sixth12FourData
import Definitions.hex_c0.hex_b2.Def_DerivativeChainContinuation_Sixth12GraphCoefficientDefs
import Definitions.hex_60.hex_fe.Def_DerivativeChainContinuation_Sixth12OneData
import Definitions.hex_58.hex_a2.Def_DerivativeChainContinuation_Sixth12ThreeData
import Definitions.hex_1c.hex_e7.Def_DerivativeChainContinuation_Sixth12TwoData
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


theorem solution (i : Fin 4) :
    (∑ k : Fin 22,|sixth12InverseCoefficients i k.succ.succ.succ| *
      ((2*k.val+3:ℕ):ℝ)*(5/3:ℝ)^(k.val+1))≤ sixth12PolynomialDelta i := by
  fin_cases i
  · change (∑ k : Fin 22,|sixth12OnePCoeffs k.succ.succ.succ| *((2*k.val+3:ℕ):ℝ)*(5/3:ℝ)^(k.val+1))≤(1/1000)
    let weights : Fin 22 → ℝ := ![(113769688023/140737488355328),(15081636537/281474976710656),(1056661695/281474976710656),(76400231/281474976710656),(5636813/281474976710656),(421773/281474976710656),(31887/281474976710656),(1215/140737488355328),(187/281474976710656),(15/281474976710656),(1/140737488355328),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656)]
    have ht (k : Fin 22) : |sixth12OnePCoeffs k.succ.succ.succ| *((2*k.val+3:ℕ):ℝ)*(5/3:ℝ)^(k.val+1)≤weights k := by
      fin_cases k <;> norm_num [Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,weights,sixth12OnePCoeffs]
    calc
      _≤∑ k : Fin 22,weights k := Finset.sum_le_sum (fun k _ => ht k)
      _≤(1/1000) := by norm_num [weights,Fin.sum_univ_succ]
  · change (∑ k : Fin 22,|sixth12TwoPCoeffs k.succ.succ.succ| *((2*k.val+3:ℕ):ℝ)*(5/3:ℝ)^(k.val+1))≤(3/125)
    let weights : Fin 22 → ℝ := ![(6483130381377/281474976710656),(41508307555/140737488355328),(55739577121/140737488355328),(3000433601/140737488355328),(2374984807/281474976710656),(211416621/281474976710656),(51602443/281474976710656),(6786607/281474976710656),(1114479/281474976710656),(206137/281474976710656),(23039/281474976710656),(1513/70368744177664),(109/70368744177664),(173/281474976710656),(7/281474976710656),(5/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656),(1/281474976710656)]
    have ht (k : Fin 22) : |sixth12TwoPCoeffs k.succ.succ.succ| *((2*k.val+3:ℕ):ℝ)*(5/3:ℝ)^(k.val+1)≤weights k := by
      fin_cases k <;> norm_num [Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,weights,sixth12TwoPCoeffs]
    calc
      _≤∑ k : Fin 22,weights k := Finset.sum_le_sum (fun k _ => ht k)
      _≤(3/125) := by norm_num [weights,Fin.sum_univ_succ]
  · change (∑ k : Fin 22,|sixth12ThreePCoeffs k.succ.succ.succ| *((2*k.val+3:ℕ):ℝ)*(5/3:ℝ)^(k.val+1))≤(12/125)
    let weights : Fin 22 → ℝ := ![(505798014619/17592186044416),(4971924976543/140737488355328),(4975598471925/281474976710656),(2235625616851/281474976710656),(978692322545/281474976710656),(52725764785/35184372088832),(179056548799/281474976710656),(75268863247/281474976710656),(3933273457/35184372088832),(6554962257/140737488355328),(5450073361/281474976710656),(1131347817/140737488355328),(234680599/70368744177664),(194661353/140737488355328),(161457409/281474976710656),(66966615/281474976710656),(27781875/281474976710656),(2882307/70368744177664),(4786241/281474976710656),(496931/70368744177664),(412915/140737488355328),(171621/140737488355328)]
    have ht (k : Fin 22) : |sixth12ThreePCoeffs k.succ.succ.succ| *((2*k.val+3:ℕ):ℝ)*(5/3:ℝ)^(k.val+1)≤weights k := by
      fin_cases k <;> norm_num [Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,weights,sixth12ThreePCoeffs]
    calc
      _≤∑ k : Fin 22,weights k := Finset.sum_le_sum (fun k _ => ht k)
      _≤(12/125) := by norm_num [weights,Fin.sum_univ_succ]
  · change (∑ k : Fin 22,|sixth12FourPCoeffs k.succ.succ.succ| *((2*k.val+3:ℕ):ℝ)*(5/3:ℝ)^(k.val+1))≤(59/500)
    let weights : Fin 22 → ℝ := ![(14348359239235/281474976710656),(2510487051183/70368744177664),(4863062655989/281474976710656),(278712643735/35184372088832),(245265417635/70368744177664),(6594030573/4398046511104),(89502457235/140737488355328),(75262079071/281474976710656),(31467301947/281474976710656),(13110130665/281474976710656),(5450050321/281474976710656),(2262689583/281474976710656),(58670177/17592186044416),(389322879/281474976710656),(80728701/140737488355328),(33483305/140737488355328),(27781875/281474976710656),(2882307/70368744177664),(4786241/281474976710656),(496931/70368744177664),(412915/140737488355328),(171621/140737488355328)]
    have ht (k : Fin 22) : |sixth12FourPCoeffs k.succ.succ.succ| *((2*k.val+3:ℕ):ℝ)*(5/3:ℝ)^(k.val+1)≤weights k := by
      fin_cases k <;> norm_num [Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,weights,sixth12FourPCoeffs]
    calc
      _≤∑ k : Fin 22,weights k := Finset.sum_le_sum (fun k _ => ht k)
      _≤(59/500) := by norm_num [weights,Fin.sum_univ_succ]
