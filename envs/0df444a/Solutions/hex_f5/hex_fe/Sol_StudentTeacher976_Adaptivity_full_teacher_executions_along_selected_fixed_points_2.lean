-- Prove2me | solution 2 for StudentTeacher976.Adaptivity.full_teacher_executions_along_selected_fixed_points
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T08:09:09.331766+00:00
-- url     : https://prove2.me/submissions/9256e0c1-d249-4cce-8252-28bcda6adfa7

import Definitions.hex_2e.hex_ab.Def_StudentTeacher976_Adaptivity_Teacher
import Theorems.hex_12.hex_6a.Thm_StudentTeacher976_Adaptivity_inverse_polynomial_mean_teacher_deficit_obstruction

set_option autoImplicit false

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.AdviceSemantic
theorem words_spec (n : ℕ) (w : Word) : w ∈ wordsOfLength n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [wordsOfLength, List.length_eq_zero_iff]
  | succ n ih =>
    cases w with
    | nil => simp [wordsOfLength]
    | cons b w =>
      cases b <;> simp [wordsOfLength, ih]

theorem leastWitness_spec {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    {x : Word} (hx : ∃ y, ValidWitness W x y) :
    ∃ y, leastWitness W x = some y ∧ ValidWitness W x y := by
  classical
  obtain ⟨y, hylen, hy⟩ := hx
  have hex : ∃ y ∈ wordsOfLength (W.length.eval x.length), W.test x y :=
    ⟨y, (words_spec _ _).mpr hylen, hy⟩
  have hn : (leastWitness W x).isSome := by
    simpa [leastWitness, List.find?_isSome] using hex
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hn
  refine ⟨z, hz, ?_⟩
  have hmem := List.mem_of_find?_eq_some (show _ = some z from hz)
  have htest := List.find?_some (show _ = some z from hz)
  exact ⟨(words_spec _ _).mp hmem, of_decide_eq_true htest⟩

theorem teacher_spec {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    {n k : ℕ} {X : List Word} (hX : TupleShape n k X)
    {B : List (List Word)} {z : TupleReply} (hz : teacher W X B = some z) :
    ReplyShape W n k z ∧ ∀ Y ∈ B, ¬ TupleTest W X Y z := by
  classical
  unfold teacher at hz
  obtain ⟨j, hj, hrest⟩ := Option.bind_eq_some_iff.mp hz
  have hjprop := List.find?_some hj
  have hjmem := List.mem_of_find?_eq_some hj
  have hjlt : j < X.length := List.mem_range.mp hjmem
  have hjp : (∃ w, ValidWitness W (X.getD j []) w) ∧
      ¬ ∃ Y ∈ B, ValidWitness W (X.getD j []) (Y.getD j []) := by
    simpa using hjprop
  obtain ⟨w, hw, hvalid⟩ := leastWitness_spec W hjp.1
  simp only [hw, Option.map_some, Option.some.injEq] at hrest
  subst z
  have hlen : ∀ j < X.length, (X.getD j []).length = n := by
    intro j hj
    apply hX.2
    rw [List.getD_eq_getElem _ _ hj]
    exact List.getElem_mem _
  constructor
  · refine ⟨by simpa [hX.1] using hjlt, ?_, ?_⟩
    · simp [TupleShape, hX.1]
    · intro y hy
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
      have halt := List.mem_range.mp ha
      by_cases h : a = j
      · subst a
        rw [if_pos rfl]
        exact hvalid.1.trans (congrArg (fun l => W.length.eval l) (hlen j hjlt))
      · simp only [if_neg h, List.length_replicate, hlen a halt]
  · intro Y hY htest
    apply hjp.2
    refine ⟨Y, hY, htest.2.2 hjlt ?_⟩
    simpa [List.getD_map, hjlt] using hvalid

theorem trace_le {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (f : TupleStudent) (q : ℕ) (X : List Word) (t : ℕ) :
    (fixedTrace W f q X t).length ≤ t := by
  induction t with
  | zero => simp [fixedTrace]
  | succ t ih =>
    simp only [fixedTrace]
    split
    · omega
    · split <;> simp_all <;> omega

theorem trace_spec {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (f : TupleStudent) (q n k : ℕ) (X : List Word) (hX : TupleShape n k X) (t : ℕ) :
    (∀ z ∈ fixedTrace W f q X t, ReplyShape W n k z) ∧
    ∀ s, s < (fixedTrace W f q X t).length →
      teacher W X (normalize W f X s
        (((fixedTrace W f q X t).take s).map fun z => List.replicate q z)) =
        some ((fixedTrace W f q X t).getD s (0, [])) := by
  classical
  induction t with
  | zero => simp [fixedTrace]
  | succ t ih =>
    rw [fixedTrace]
    split
    · exact ih
    · rename_i hfull
      have hlen : (fixedTrace W f q X t).length = t := by
        have := trace_le W f q X t
        omega
      split
      · exact ih
      · rename_i z hz
        constructor
        · intro z' hz'
          rcases List.mem_append.mp hz' with h | h
          · exact ih.1 z' h
          · have heq : z' = z := by simpa using h
            subst z'
            exact (teacher_spec W hX hz).1
        · intro s hs
          have hsle : s ≤ t := by simpa [hlen] using hs
          by_cases hst : s < t
          · rw [List.take_append_of_le_length (by omega), List.getD_append _ _ _ _ (by omega)]
            exact ih.2 s (by omega)
          · have heq : s = t := by omega
            subst s
            rw [List.take_append_of_le_length (by omega), List.getD_append_right _ _ _ _ (by omega)]
            have htake : (fixedTrace W f q X t).take t = fixedTrace W f q X t :=
              List.take_of_length_le (by omega)
            rw [htake]
            simpa [hlen] using hz


end StudentTeacher976.Adaptivity.AdviceSemantic
end

section
set_option autoImplicit false
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)
open scoped BigOperators Classical
theorem solution (i : ℕ)
    (hardness : ¬StudentTeacher976.Adaptivity.Sigma (i+1)⊆DeltaPoly i)
    (r : ℕ→ℕ) (hr : AdmissibleRounds r) :
    ∃(L : Language)(W : WitnessPresentation i L),L∈StudentTeacher976.Adaptivity.Sigma (i+1) ∧
      ∀(κ : ℕ→ℕ)(d : ℕ),
      (∀n : ℕ,0<n → 0<κ n ∧ κ n≤(n+1)^d ∧ κ n=r (n*κ n)) →
      ∀(q : ℕ→ℕ),AdmissibleQueries q → ∀(f : TupleStudent),
      (∃F : Word→Word,InFPAdvice i F ∧
        ∀(X : List Word)(t : ℕ)(H : List (List TupleReply)),
          F (tup [tup X,List.replicate (t+1) true,
            tup (H.map fun B=>tup (B.map encodeReply))])=tup ((f X t H).map tup)) →
      (∀n : ℕ,0<n → TupleStudentShape W n (κ n) (resource q (n*κ n)) f) →
      ∀(B : ℕ→List Word)(p : Polynomial ℕ),(∀n,(B n).length≤p.eval n) →
      ∀N : ℕ,∃(n : ℕ)(V : Finset Word),
        0<n ∧ N≤n ∧ (∀a∈V,a∈positiveInputs W n ∧ a∉B n) ∧ V.card=κ n ∧
        (fixedTrace W f (resource q (n*κ n)) (V.sort (·≤·)) (κ n)).length=κ n := by
  classical
  obtain ⟨L,W,hL,hdense⟩ := inverse_polynomial_mean_teacher_deficit_obstruction i hardness
  refine ⟨L,W,hL,?_⟩
  intro κ e hκ q hq f hf hs E p hE N
  have hthreshold : ∀ n : ℕ, 0 < n → κ n-1 ≤ κ n-1 ∧ κ n-1 ≤ ((Polynomial.X+1)^e).eval n := by
    intro n hn
    refine ⟨le_rfl,?_⟩
    have ht := (Nat.sub_le (κ n) 1).trans (hκ n hn).2.1
    simpa only [Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one] using ht
  obtain ⟨n,V,hn,hN,hV,hbig,hless⟩ := hdense κ e (fun n hn => ⟨(hκ n hn).1,(hκ n hn).2.1⟩)
    q hq f hf hs (fun _ => 1) (fun n => κ n-1) 1 ((Polynomial.X+1)^e) p
    (by intro n hn;simp) hthreshold E hE N
  simp only [Nat.one_mul] at hless
  have hfull : ∃ T ∈ V.powersetCard (κ n),
      (fixedTrace W f (resource q (n*κ n)) (T.sort (·≤·)) (κ n)).length = κ n := by
    by_contra hnone
    have hcount : V.card.choose (κ n) ≤ ∑ T ∈ V.powersetCard (κ n),
        (κ n-(fixedTrace W f (resource q (n*κ n)) (T.sort (·≤·)) (κ n)).length) := by
      calc
        V.card.choose (κ n) = ∑ _T ∈ V.powersetCard (κ n), 1 := by simp
        _ ≤ ∑ T ∈ V.powersetCard (κ n),
            (κ n-(fixedTrace W f (resource q (n*κ n)) (T.sort (·≤·)) (κ n)).length) := by
          apply Finset.sum_le_sum
          intro T hT
          have hle := AdviceSemantic.trace_le W f (resource q (n*κ n)) (T.sort (·≤·)) (κ n)
          have hne : (fixedTrace W f (resource q (n*κ n)) (T.sort (·≤·)) (κ n)).length ≠ κ n :=
            fun he => hnone ⟨T,hT,he⟩
          have hlt : (fixedTrace W f (resource q (n*κ n)) (T.sort (·≤·)) (κ n)).length < κ n := by omega
          exact Nat.succ_le_of_lt (Nat.sub_pos_iff_lt.mpr hlt)
    exact (Nat.not_lt_of_ge hcount) hless
  obtain ⟨T,hT,hfull⟩ := hfull
  obtain ⟨hTV,hTcard⟩ := Finset.mem_powersetCard.mp hT
  exact ⟨n,T,hn,hN,fun a ha => hV a (hTV ha),hTcard,hfull⟩
end
