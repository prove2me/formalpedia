-- Prove2me | solution 3 for StudentTeacher976.Adaptivity.uniform_deficit_sensitive_advice_decision
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T07:44:32.265492+00:00
-- url     : https://prove2.me/submissions/fdf8f2e2-2e74-4d2c-b317-b365bc2ac9bd

import Theorems.hex_65.hex_5c.Thm_StudentTeacher976_Adaptivity_uniform_advice_from_averaged_teacher_deficits

set_option autoImplicit false

section
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)
open scoped BigOperators Classical
theorem solution (i : ℕ) (L : Language) (W : WitnessPresentation i L)
    (q : ℕ → ℕ) (hq : PolyTimeLength q) (f : TupleStudent)
    (hf : ∃ F : Word → Word, InFPAdvice i F ∧
      ∀ (X : List Word) (t : ℕ) (H : List (List TupleReply)),
        F (tup [tup X,List.replicate (t+1) true,
          tup (H.map fun B => tup (B.map encodeReply))]) = tup ((f X t H).map tup)) :
    ∃ F : Word → Word, InFPAdvice i F ∧
      (∀ x a : Word, (F (tup [x,a])).headD false = true → x ∈ L) ∧
      ∀ n k d : ℕ, 0 < k → 0 < resource q (n*k) → 0 < d → d ≤ k →
        TupleStudentShape W n k (resource q (n*k)) f →
        (∀ V : Finset Word, (∀ a ∈ V, a ∈ positiveInputs W n) → V.card = k →
          (fixedTrace W f (resource q (n*k)) (V.sort (·≤·)) k).length+d ≤ k) →
        ∃ a : Word,
          a.length ≤ 20*((((k-d)/d+1)*(n+1))+1)*(k+1)*(n+W.length.eval n+10) ∧
          ∀ x : Word, x.length = n → ((F (tup [x,a])).headD false = true ↔ x ∈ L) := by
  obtain ⟨F,hFi,hsound,hdecision⟩ := uniform_advice_from_averaged_teacher_deficits i L W q hq f hf
  refine ⟨F,hFi,hsound,?_⟩
  intro n k d hk hqpos hd hdk hs hfast
  have haverage : ∀ V : Finset Word, (∀ a ∈ V, a ∈ positiveInputs W n) → k-1 < V.card →
      V.card.choose k*d ≤ ∑ T ∈ V.powersetCard k,
        (k-(fixedTrace W f (resource q (n*k)) (T.sort (·≤·)) k).length) := by
    intro V hVpos hbig
    calc
      V.card.choose k*d = ∑ _T ∈ V.powersetCard k, d := by simp
      _ ≤ ∑ T ∈ V.powersetCard k,
          (k-(fixedTrace W f (resource q (n*k)) (T.sort (·≤·)) k).length) := by
        apply Finset.sum_le_sum
        intro T hT
        obtain ⟨hTV,hTk⟩ := Finset.mem_powersetCard.mp hT
        have hh := hfast T (fun a ha => hVpos a (hTV ha)) hTk
        have hle := Nat.le_sub_of_add_le (Nat.add_comm _ _ ▸ hh)
        convert hle using 1 <;> congr 6
  obtain ⟨a,ha,haspec⟩ := hdecision n k d (k-1) hk hqpos hd hdk le_rfl hs haverage
  refine ⟨a,?_,haspec⟩
  simpa only [Nat.max_eq_left (Nat.sub_le k 1)] using ha
end
