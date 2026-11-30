-- Prove2me | solution 2 for StudentTeacher976.Adaptivity.positive_fixed_teacher_short_traces_give_advice
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T05:26:51.01336+00:00
-- url     : https://prove2.me/submissions/ddf3f355-ec51-46fa-b6c5-1e456d672aa1

import Theorems.hex_d5.hex_4c.Thm_StudentTeacher976_Adaptivity_eventual_positive_short_traces_give_advice

set_option autoImplicit false

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)
theorem solution (i : ℕ) (L : Language) (W : WitnessPresentation i L)
    (r q : ℕ → ℕ) (hr : AdmissibleRounds r) (hq : AdmissibleQueries q)
    (f : TupleStudent)
    (hf : ∃ F : Word → Word, InFPAdvice i F ∧
      ∀ (X : List Word) (t : ℕ) (H : List (List TupleReply)),
        F (tup [tup X,List.replicate (t+1) true,
          tup (H.map fun B => tup (B.map encodeReply))]) = tup ((f X t H).map tup))
    (hstudents : ∀ n k : ℕ,0<n → 0<k → k=resource r (n*k) →
      TupleStudentShape W n k (resource q (n*k)) f ∧
      (∀V : Finset Word,(∀a∈V,a∈positiveInputs W n) → V.card=k →
        (fixedTrace W f (resource q (n*k)) (V.sort (·≤·)) k).length<k))
    (hpoints : ∃ d : ℕ, ∀ n : ℕ, 0 < n → ∃ k : ℕ,
      0 < k ∧ k ≤ (n+1)^d ∧ k = r (n*k)) :
    L ∈ DeltaPoly i := by
  apply eventual_positive_short_traces_give_advice i L W r q hr hq 0 f hf ?_ ?_
  · intro n k hn _ hk he
    exact hstudents n k hn hk he
  · obtain ⟨d,hd⟩ := hpoints
    exact ⟨d,fun n hn _ => hd n hn⟩
end
