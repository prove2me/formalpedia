-- Prove2me | solution 4 for StudentTeacher976.Adaptivity.positive_fixed_teacher_short_traces_give_advice
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T08:06:46.847666+00:00
-- url     : https://prove2.me/submissions/265455ee-5d28-4bd9-9888-6f33a0ecfa99

import Theorems.hex_5e.hex_dc.Thm_StudentTeacher976_Adaptivity_averaged_deficit_polynomial_advice_criterion

set_option autoImplicit false

section
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)
open scoped BigOperators Classical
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
  classical
  obtain ⟨e,hpoints⟩ := hpoints
  have hpick : ∀ n : ℕ, ∃ k : ℕ, 0 < k ∧ k ≤ (n+1)^e ∧ (0 < n → k = r (n*k)) := by
    intro n
    by_cases hn : n = 0
    · subst n
      exact ⟨1,by omega,by simp,by intro hh;omega⟩
    · obtain ⟨k,hk,hkb,hfix⟩ := hpoints n (by omega)
      exact ⟨k,hk,hkb,fun _ => hfix⟩
  choose κ hk hkbound hkfix using hpick
  have hthreshold : ∀ n : ℕ, 0 < n → κ n-1 ≤ κ n-1 ∧ κ n-1 ≤ ((Polynomial.X+1)^e).eval n := by
    intro n hn
    refine ⟨le_rfl,?_⟩
    have ht := (Nat.sub_le (κ n) 1).trans (hkbound n)
    simpa only [Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one] using ht
  apply averaged_deficit_polynomial_advice_criterion i L W q hq f hf κ (fun _ => 1)
    (fun n => κ n-1) e 1 ((Polynomial.X+1)^e) 0
    (fun n _ => ⟨hk n,hkbound n⟩) (by intro n hn;simp) hthreshold (fun _ => []) (by intro n;simp) 0
  intro n hN hn
  have hsize : κ n = resource r (n*κ n) := by
    unfold resource
    rw [Nat.max_eq_right (show 1 ≤ n*κ n from Nat.mul_pos hn (hk n))]
    exact hkfix n hn
  obtain ⟨hs,hshort⟩ := hstudents n (κ n) hn (hk n) hsize
  refine ⟨hs,?_⟩
  intro V hVpos havoid hbig
  simp only [Nat.one_mul]
  calc
    V.card.choose (κ n) = ∑ _T ∈ V.powersetCard (κ n), 1 := by simp
    _ ≤ ∑ T ∈ V.powersetCard (κ n),
        (κ n-(fixedTrace W f (resource q (n*κ n)) (T.sort (·≤·)) (κ n)).length) := by
      apply Finset.sum_le_sum
      intro T hT
      obtain ⟨hTV,hTk⟩ := Finset.mem_powersetCard.mp hT
      have hh := hshort T (fun a ha => hVpos a (hTV ha)) hTk
      convert (Nat.succ_le_of_lt (Nat.sub_pos_iff_lt.mpr hh)) using 1 <;> congr 6
end
