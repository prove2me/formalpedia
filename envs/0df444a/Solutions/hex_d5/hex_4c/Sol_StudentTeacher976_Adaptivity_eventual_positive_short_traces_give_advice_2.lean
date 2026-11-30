-- Prove2me | solution 2 for StudentTeacher976.Adaptivity.eventual_positive_short_traces_give_advice
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T05:35:13.781652+00:00
-- url     : https://prove2.me/submissions/982ed049-2182-49bc-be9b-a8ab31e965fc

import Theorems.hex_40.hex_07.Thm_StudentTeacher976_Adaptivity_eventual_short_traces_outside_polynomial_exceptions_give_advice

set_option autoImplicit false

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)
theorem solution (i : ℕ) (L : Language) (W : WitnessPresentation i L)
    (r q : ℕ → ℕ) (hr : AdmissibleRounds r) (hq : AdmissibleQueries q)
    (N : ℕ) (f : TupleStudent)
    (hf : ∃ F : Word → Word, InFPAdvice i F ∧
      ∀ (X : List Word) (t : ℕ) (H : List (List TupleReply)),
        F (tup [tup X,List.replicate (t+1) true,
          tup (H.map fun B => tup (B.map encodeReply))]) = tup ((f X t H).map tup))
    (hstudents : ∀ n k : ℕ,0<n → N≤n → 0<k → k=resource r (n*k) →
      TupleStudentShape W n k (resource q (n*k)) f ∧
      (∀V : Finset Word,(∀a∈V,a∈positiveInputs W n) → V.card=k →
        (fixedTrace W f (resource q (n*k)) (V.sort (·≤·)) k).length<k))
    (hpoints : ∃ d : ℕ, ∀ n : ℕ, 0 < n → N≤n → ∃ k : ℕ,
      0 < k ∧ k ≤ (n+1)^d ∧ k = r (n*k)) :
    L ∈ DeltaPoly i := by
  apply eventual_short_traces_outside_polynomial_exceptions_give_advice i L W r q hr hq N
    (fun _=>[]) 0 (by simp) f hf ?_ hpoints
  intro n k hn hN hk he
  obtain ⟨hs,ht⟩ := hstudents n k hn hN hk he
  refine ⟨hs,?_⟩
  intro V hV hVk
  exact ht V (fun a ha => (hV a ha).1) hVk
end
