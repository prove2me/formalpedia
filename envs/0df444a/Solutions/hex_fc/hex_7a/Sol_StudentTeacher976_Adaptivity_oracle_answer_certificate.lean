-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.oracle_answer_certificate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:10:57.651271+00:00
-- url     : https://prove2.me/submissions/7e2d89dc-a176-40df-818b-d37a789e897f

import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity

set_option autoImplicit false

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.QuantifierProduct

theorem altLen_dual (ls : List ℕ) (b : Bool) (V : List Word → Prop) :
    (¬AvgPHETH.AltLen ls b V) ↔ AvgPHETH.AltLen ls (!b) (fun ys => ¬V ys) := by
  classical
  induction ls generalizing b V with
  | nil => simp [AvgPHETH.AltLen]
  | cons n ns ih =>
    cases b with
    | false =>
      simp only [AvgPHETH.AltLen,Bool.not_false,not_forall,exists_prop]
      apply exists_congr
      intro w
      apply and_congr_right
      intro hw
      exact ih true _
    | true =>
      simp only [AvgPHETH.AltLen,Bool.not_true,not_exists,not_and]
      apply forall_congr'
      intro w
      apply imp_congr_right
      intro hw
      exact ih false _

theorem altLen_zero_head (ls : List ℕ) (b : Bool) (V : List Word → Prop) :
    AvgPHETH.AltLen (0::ls) b (fun ys => V ys.tail) ↔ AvgPHETH.AltLen ls (!b) V := by
  cases b <;> simp [AvgPHETH.AltLen]

theorem altLen_zero_tail (ls : List ℕ) (b : Bool) (V : List Word → Prop) :
    AvgPHETH.AltLen (ls++[0]) b (fun ys => V (ys.take ls.length)) ↔
      AvgPHETH.AltLen ls b V := by
  induction ls generalizing b V with
  | nil => cases b <;> simp [AvgPHETH.AltLen]
  | cons n ns ih =>
    cases b <;> simp only [List.cons_append,List.length_cons,AvgPHETH.AltLen]
    · apply forall_congr'
      intro w
      apply imp_congr_right
      intro hw
      simpa only [List.take_succ_cons] using ih true (fun ys => V (w::ys))
    · apply exists_congr
      intro w
      apply and_congr_right
      intro hw
      simpa only [List.take_succ_cons] using ih false (fun ys => V (w::ys))

def verdictLengths (ms : List ℕ) (answer : Bool) : List ℕ :=
  if answer then ms++[0] else 0::ms

def verdictMatrix (ms : List ℕ) (answer : Bool) (V : List Word → Prop) (ys : List Word) : Prop :=
  if answer then V (ys.take ms.length) else ¬V ys.tail

theorem correct_response (ms : List ℕ) (answer : Bool) (V : List Word → Prop) :
    (AvgPHETH.AltLen ms true V ↔ answer=true) ↔
      AvgPHETH.AltLen (verdictLengths ms answer) true (verdictMatrix ms answer V) := by
  cases answer with
  | false =>
    simp only [Bool.false_eq_true,iff_false,verdictLengths,verdictMatrix,↓reduceIte]
    change (¬AvgPHETH.AltLen ms true V) ↔
      AvgPHETH.AltLen (0::ms) true (fun ys => ¬V ys.tail)
    exact (altLen_dual ms true V).trans (altLen_zero_head ms true (fun ys => ¬V ys)).symm
  | true =>
    simp only [iff_true,verdictLengths,verdictMatrix,↓reduceIte]
    change AvgPHETH.AltLen ms true V ↔
      AvgPHETH.AltLen (ms++[0]) true (fun ys => V (ys.take ms.length))
    exact (altLen_zero_tail ms true V).symm

end StudentTeacher976.Adaptivity.QuantifierProduct
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open QuantifierProduct

theorem solution (ms : List ℕ) (answer : Bool) (V : List Word → Prop) :
    (AvgPHETH.AltLen ms true V ↔ answer=true) ↔
      (if answer then AvgPHETH.AltLen (ms++[0]) true (fun ys => V (ys.take ms.length))
       else AvgPHETH.AltLen (0::ms) true (fun ys => ¬V ys.tail)) := by
  cases answer with
  | false =>
    have h := correct_response ms false V
    change ((AvgPHETH.AltLen ms true V ↔ false=true) ↔
      AvgPHETH.AltLen (0::ms) true (fun ys => ¬V ys.tail)) at h
    simpa only [Bool.false_eq_true,↓reduceIte] using h
  | true =>
    have h := correct_response ms true V
    change ((AvgPHETH.AltLen ms true V ↔ true=true) ↔
      AvgPHETH.AltLen (ms++[0]) true (fun ys => V (ys.take ms.length))) at h
    simpa only [Bool.true_eq,↓reduceIte] using h
end
