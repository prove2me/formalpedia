-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.dense_full_teacher_execution_universes
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T08:16:56.070564+00:00
-- url     : https://prove2.me/submissions/6edc6a8c-1bb8-4662-8f85-4319e0b49b0d

import Theorems.hex_5e.hex_dc.Thm_StudentTeacher976_Adaptivity_averaged_deficit_polynomial_advice_criterion
import Theorems.hex_d4.hex_ea.Thm_StudentTeacher976_Adaptivity_sigma_witness_presentation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum
import Definitions.hex_2e.hex_ab.Def_StudentTeacher976_Adaptivity_Teacher
import Mathlib.Tactic.Linarith

set_option autoImplicit false

section
set_option autoImplicit false
open scoped BigOperators
namespace StudentTeacher976.Adaptivity.TraceDeficitCounting

theorem sandwich {α : Type*} [DecidableEq α] (F : Finset α) (ℓ : α → ℕ) (k : ℕ)
    (hbound : ∀ a ∈ F, ℓ a ≤ k) :
    (F.filter fun a => ℓ a < k).card ≤ ∑ a ∈ F, (k-ℓ a) ∧
    (∑ a ∈ F, (k-ℓ a)) ≤ k*(F.filter fun a => ℓ a < k).card ∧
    (F.filter fun a => ℓ a < k).card+(F.filter fun a => ℓ a = k).card = F.card := by
  let S := F.filter fun a => ℓ a < k
  have hsum : (∑ a ∈ S, (k-ℓ a)) = ∑ a ∈ F, (k-ℓ a) := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro a ha hnot
    have hn : ¬ ℓ a < k := fun h => hnot (Finset.mem_filter.mpr ⟨ha,h⟩)
    exact Nat.sub_eq_zero_of_le (Nat.le_of_not_gt hn)
  have hlo : S.card ≤ ∑ a ∈ S, (k-ℓ a) := by
    calc
      S.card = ∑ _a ∈ S, 1 := by simp
      _ ≤ ∑ a ∈ S, (k-ℓ a) := Finset.sum_le_sum fun a ha =>
        Nat.succ_le_of_lt (Nat.sub_pos_iff_lt.mpr (Finset.mem_filter.mp ha).2)
  have hup : (∑ a ∈ S, (k-ℓ a)) ≤ k*S.card := by
    calc
      _ ≤ ∑ _a ∈ S, k := Finset.sum_le_sum fun a ha => Nat.sub_le k (ℓ a)
      _ = _ := by simp [Nat.mul_comm]
  refine ⟨?_,?_,?_⟩
  · exact hlo.trans_eq hsum
  · exact hsum.symm.trans_le hup
  · have hpart := Finset.card_filter_add_card_filter_not (s := F) (p := fun a => ℓ a < k)
    have heq : (F.filter fun a => ¬ ℓ a < k) = F.filter fun a => ℓ a = k := by
      ext a
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨ha,hn⟩
        exact ⟨ha,(hbound a ha).antisymm (Nat.le_of_not_gt hn)⟩
      · rintro ⟨ha,he⟩
        exact ⟨ha,by omega⟩
    rw [heq] at hpart
    exact hpart
end StudentTeacher976.Adaptivity.TraceDeficitCounting
end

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
open scoped BigOperators Classical
namespace StudentTeacher976.Adaptivity.FullTeacherTraceDensity
open QAdvFew.PoQOracle
open AdviceComputations (InFPAdvice)

/-- Hard languages force near-complete families of full actual teacher runs. -/
theorem exists_hard_language (i : ℕ) (hardness : ¬ StudentTeacher976.Adaptivity.Sigma (i+1) ⊆ DeltaPoly i) :
    ∃ (L : Language) (W : WitnessPresentation i L), L ∈ StudentTeacher976.Adaptivity.Sigma (i+1) ∧
      ∀ (κ : ℕ → ℕ) (e : ℕ),
        (∀ n : ℕ, 0 < n → 0 < κ n ∧ κ n ≤ (n+1)^e) →
      ∀ (q : ℕ → ℕ), AdmissibleQueries q → ∀ (f : TupleStudent),
        (∃ F : Word → Word, InFPAdvice i F ∧
          ∀ (X : List Word) (t : ℕ) (H : List (List TupleReply)),
            F (tup [tup X,List.replicate (t+1) true,
              tup (H.map fun B => tup (B.map encodeReply))]) = tup ((f X t H).map tup)) →
        (∀ n : ℕ, 0 < n → TupleStudentShape W n (κ n) (resource q (n*κ n)) f) →
      ∀ (σ b : ℕ → ℕ) (p B cE : Polynomial ℕ),
        (∀ n : ℕ, 0 < n → 0 < σ n ∧ σ n ≤ p.eval n) →
        (∀ n : ℕ, 0 < n → κ n-1 ≤ b n ∧ b n ≤ B.eval n) →
      ∀ (E : ℕ → List Word), (∀ n, (E n).length ≤ cE.eval n) →
      ∀ N : ℕ, ∃ (n : ℕ) (V : Finset Word),
        0 < n ∧ N ≤ n ∧ (∀ a ∈ V, a ∈ positiveInputs W n ∧ a ∉ E n) ∧ b n < V.card ∧
        (σ n-1)*V.card.choose (κ n) < σ n *
          ((V.powersetCard (κ n)).filter fun T =>
            (fixedTrace W f (resource q (n*κ n)) (T.sort (·≤·)) (κ n)).length = κ n).card := by
  classical
  obtain ⟨L,hL,hhard⟩ : ∃ L : Language, L ∈ StudentTeacher976.Adaptivity.Sigma (i+1) ∧ L ∉ DeltaPoly i := by
    simpa only [Set.not_subset] using hardness
  obtain ⟨W⟩ := sigma_witness_presentation i L hL
  refine ⟨L,W,hL,?_⟩
  intro κ e hκ q hq f hf hs σ b p B cE hσ hb E hE N
  by_contra hbad
  apply hhard
  apply averaged_deficit_polynomial_advice_criterion i L W q hq f hf κ σ b e p B cE hκ hσ hb E hE N
  intro n hN hn
  refine ⟨hs n hn,?_⟩
  intro V hpos havoid hbig
  let A := V.powersetCard (κ n)
  let ℓ := fun T : Finset Word => (fixedTrace W f (resource q (n*κ n)) (T.sort (·≤·)) (κ n)).length
  have hbound : ∀ T ∈ A, ℓ T ≤ κ n := fun T hT =>
    AdviceSemantic.trace_le W f (resource q (n*κ n)) (T.sort (·≤·)) (κ n)
  obtain ⟨hlo,hup,hpart⟩ := TraceDeficitCounting.sandwich A ℓ (κ n) hbound
  have hnondense : ¬ (σ n-1)*A.card < σ n*(A.filter fun T => ℓ T = κ n).card := by
    intro hdensity
    apply hbad ⟨n,V,hn,hN,fun a ha => ⟨hpos a ha,havoid a ha⟩,hbig,?_⟩
    simpa only [A,ℓ,Finset.card_powersetCard] using hdensity
  have hle := Nat.le_of_not_gt hnondense
  have hscale : σ n-1+1 = σ n := Nat.sub_add_cancel (hσ n hn).1
  have hmul : σ n*(A.filter fun T => ℓ T < κ n).card+
      σ n*(A.filter fun T => ℓ T = κ n).card = σ n*A.card := by
    simpa only [Nat.mul_add] using congrArg (fun z : ℕ => σ n*z) hpart
  have hscaleN : (σ n-1)*A.card+A.card = σ n*A.card := by
    calc
      _ = (σ n-1+1)*A.card := by ring
      _ = _ := by rw [hscale]
  have hadd : (σ n-1)*A.card+A.card ≤
      σ n*(A.filter fun T => ℓ T < κ n).card+(σ n-1)*A.card := by
    calc
      _ = σ n*(A.filter fun T => ℓ T < κ n).card+
          σ n*(A.filter fun T => ℓ T = κ n).card := hscaleN.trans hmul.symm
      _ ≤ _ := Nat.add_le_add_left hle _
  have hshort : A.card ≤ σ n*(A.filter fun T => ℓ T < κ n).card := by omega
  have htotal := hshort.trans (Nat.mul_le_mul_left (σ n) hlo)
  simpa only [A,ℓ,Finset.card_powersetCard] using htotal

end StudentTeacher976.Adaptivity.FullTeacherTraceDensity
end

section
open QAdvFew.PoQOracle StudentTeacher976.Adaptivity
open AdviceComputations (InFPAdvice)
open scoped BigOperators Classical
theorem solution (i : ℕ) (hardness : ¬ StudentTeacher976.Adaptivity.Sigma (i+1) ⊆ DeltaPoly i) :
    ∃ (L : Language) (W : WitnessPresentation i L), L ∈ StudentTeacher976.Adaptivity.Sigma (i+1) ∧
      ∀ (κ : ℕ → ℕ) (e : ℕ),
        (∀ n : ℕ, 0 < n → 0 < κ n ∧ κ n ≤ (n+1)^e) →
      ∀ (q : ℕ → ℕ), AdmissibleQueries q → ∀ (f : TupleStudent),
        (∃ F : Word → Word, InFPAdvice i F ∧
          ∀ (X : List Word) (t : ℕ) (H : List (List TupleReply)),
            F (tup [tup X,List.replicate (t+1) true,
              tup (H.map fun B => tup (B.map encodeReply))]) = tup ((f X t H).map tup)) →
        (∀ n : ℕ, 0 < n → TupleStudentShape W n (κ n) (resource q (n*κ n)) f) →
      ∀ (σ b : ℕ → ℕ) (p B cE : Polynomial ℕ),
        (∀ n : ℕ, 0 < n → 0 < σ n ∧ σ n ≤ p.eval n) →
        (∀ n : ℕ, 0 < n → κ n-1 ≤ b n ∧ b n ≤ B.eval n) →
      ∀ (E : ℕ → List Word), (∀ n, (E n).length ≤ cE.eval n) →
      ∀ N : ℕ, ∃ (n : ℕ) (V : Finset Word),
        0 < n ∧ N ≤ n ∧ (∀ a ∈ V, a ∈ positiveInputs W n ∧ a ∉ E n) ∧ b n < V.card ∧
        (σ n-1)*V.card.choose (κ n) < σ n *
          ((V.powersetCard (κ n)).filter fun T =>
            (fixedTrace W f (resource q (n*κ n)) (T.sort (·≤·)) (κ n)).length = κ n).card := FullTeacherTraceDensity.exists_hard_language i hardness
end
