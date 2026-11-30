-- Prove2me | solution 3 for StudentTeacher976.Adaptivity.good_pair_exists_without_uniformity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T03:55:05.068153+00:00
-- url     : https://prove2.me/submissions/2d723729-79ff-4231-99cf-95f810b2d8fd

import Definitions.hex_2e.hex_ab.Def_StudentTeacher976_Adaptivity_Teacher
import Theorems.hex_7e.hex_fe.Thm_StudentTeacher976_Adaptivity_teacher_terminal_iff_positive_coverage
import Theorems.hex_30.hex_6a.Thm_StudentTeacher976_Adaptivity_fixed_teacher_trace_short
import Definitions.hex_09.hex_8b.Def_StudentTeacher976_Adaptivity_KnownWitnessSimulation
import Theorems.hex_ab.hex_85.Thm_StudentTeacher976_Adaptivity_pure_function_native_realization
import Definitions.hex_2e.hex_f1.Def_StudentTeacher976_Adaptivity_Complexity
import Theorems.hex_7b.hex_eb.Thm_StudentTeacher976_Adaptivity_uniform_realization_of_fixed_tuple_game
import Theorems.hex_14.hex_79.Thm_StudentTeacher976_Adaptivity_good_pair_exists
import Theorems.hex_61.hex_c1.Thm_StudentTeacher976_Adaptivity_uniform_normalized_single_query_simulation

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
namespace StudentTeacher976.Adaptivity.AdviceSemantic
theorem trace_short {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (f : TupleStudent) (n k q : ℕ) (X : List Word) (hX : TupleShape n k X)
    (hfshape : TupleStudentShape W n k q f)
    (hwin : TupleStudentWins W n k q (normalize W f)) :
    (fixedTrace W f q X k).length < k  := by
  exact fixed_teacher_trace_short W f n k q X hX hfshape hwin

 theorem terminal_before {i : ℕ} {L : Language} (W : WitnessPresentation i L)
     (f : TupleStudent) (q : ℕ) (X : List Word) (k : ℕ)
     (hshort : (fixedTrace W f q X k).length < k) :
     ∃ t < k, (fixedTrace W f q X t).length = t ∧
       teacher W X (normalize W f X t ((fixedTrace W f q X t).map fun z => List.replicate q z)) = none := by
   induction k with
   | zero => simp at hshort
   | succ k ih =>
     by_cases hs : (fixedTrace W f q X k).length < k
     · obtain ⟨t,ht,hlen,hterm⟩ := ih hs
       exact ⟨t,by omega,hlen,hterm⟩
     · have hlen : (fixedTrace W f q X k).length = k := by have := trace_le W f q X k; omega
       refine ⟨k,by omega,hlen,?_⟩
       rw [fixedTrace, if_neg hs] at hshort
       cases ht : teacher W X (normalize W f X k ((fixedTrace W f q X k).map fun z => List.replicate q z)) with
       | none => rfl
       | some z => simp [ht,hlen] at hshort

 theorem trace_mem_succ {i : ℕ} {L : Language} (W : WitnessPresentation i L)
     (f : TupleStudent) (q : ℕ) (X : List Word) (t : ℕ) :
     ∀ z ∈ fixedTrace W f q X t, z ∈ fixedTrace W f q X (t+1) := by
   intro z hz
   rw [fixedTrace]
   split
   · exact hz
   · split
     · exact hz
     · exact List.mem_append_left _ hz

 theorem trace_mem_mono {i : ℕ} {L : Language} (W : WitnessPresentation i L)
     (f : TupleStudent) (q : ℕ) (X : List Word) {t k : ℕ} (htk : t ≤ k) :
     ∀ z ∈ fixedTrace W f q X t, z ∈ fixedTrace W f q X k := by
   induction k with
   | zero =>
     have he : t=0 := by omega
     subst t
     exact fun _ h => h
   | succ k ih =>
     by_cases he : t=k+1
     · subst t; exact fun _ h => h
     · intro z hz
       exact trace_mem_succ W f q X k z (ih (by omega) z hz)

 theorem find_narrow {α : Type} (l : List α) (p q : α → Bool) {a : α}
     (h : l.find? p = some a) (ha : q a = true) : l.find? (fun b => p b && q b) = some a := by
   induction l with
   | nil => simp at h
   | cons b l ih =>
     by_cases hb : p b = true
     · have he : b=a := by simpa [List.find?_cons,hb] using h
       subst b
       simp [List.find?_cons,hb,ha]
     · have hh : l.find? p = some a := by simpa [List.find?_cons,hb] using h
       simpa [List.find?_cons,hb] using ih hh

 theorem find_narrow_none {α : Type} (l : List α) (p q : α → Bool)
     (h : l.find? p = none) : l.find? (fun b => p b && q b) = none := by
   induction l with
   | nil => rfl
   | cons b l ih =>
     have hb : p b ≠ true := by intro hb; simp [List.find?_cons,hb] at h
     have hh : l.find? p = none := by simpa [List.find?_cons,hb] using h
     simpa [List.find?_cons,hb] using ih hh

 noncomputable def cutTeacher {i : ℕ} {L : Language} (W : WitnessPresentation i L)
     (X : List Word) (x : Word) (batch : List (List Word)) : Option TupleReply := by
   classical
   exact ((List.range X.length).find? fun j => decide
     ((∃ z, ValidWitness W (X.getD j []) z) ∧
       ¬ ∃ Y ∈ batch, ValidWitness W (X.getD j []) (Y.getD j [])) && decide (X.getD j [] ≠ x)).bind fun j =>
       (leastWitness W (X.getD j [])).map fun z =>
         (j,(List.range X.length).map fun h =>
           if h=j then z else List.replicate (W.length.eval (X.getD h []).length) false)

 theorem cutTeacher_none {i : ℕ} {L : Language} (W : WitnessPresentation i L)
     (X : List Word) (x : Word) (batch : List (List Word)) (h : teacher W X batch = none) :
     cutTeacher W X x batch = none := by
   classical
   unfold teacher at h
   unfold cutTeacher
   generalize hp : (List.range X.length).find? (fun j => decide
     ((∃ z, ValidWitness W (X.getD j []) z) ∧
       ¬ ∃ Y ∈ batch, ValidWitness W (X.getD j []) (Y.getD j []))) = found at h ⊢
   cases found with
   | none =>
     rw [find_narrow_none _ _ _ hp]
     rfl
   | some j =>
     have hjp : (∃ z, ValidWitness W (X.getD j []) z) ∧
         ¬ ∃ Y ∈ batch, ValidWitness W (X.getD j []) (Y.getD j []) := by
       simpa using List.find?_some hp
     obtain ⟨w,hw,hvalid⟩ := leastWitness_spec W hjp.1
     simp only [Option.bind_some,hw,Option.map_some] at h
     cases h

 theorem cutTeacher_some {i : ℕ} {L : Language} (W : WitnessPresentation i L)
     (X : List Word) (x : Word) (batch : List (List Word)) (z : TupleReply)
     (h : teacher W X batch = some z) (hx : X.getD z.1 [] ≠ x) :
     cutTeacher W X x batch = some z := by
   classical
   unfold teacher at h
   unfold cutTeacher
   obtain ⟨j,hj,hr⟩ := Option.bind_eq_some_iff.mp h
   have hjp : (∃ z, ValidWitness W (X.getD j []) z) ∧
       ¬ ∃ Y ∈ batch, ValidWitness W (X.getD j []) (Y.getD j []) := by
     simpa using List.find?_some hj
   obtain ⟨w,hw,hvalid⟩ := leastWitness_spec W hjp.1
   simp only [hw,Option.map_some,Option.some.injEq] at hr
   subst z
   rw [find_narrow _ _ _ hj (by simpa using hx)]
   simp only [Option.bind_some,hw,Option.map_some]

 noncomputable def cutTrace {i : ℕ} {L : Language} (W : WitnessPresentation i L)
     (f : TupleStudent) (q : ℕ) (X : List Word) (x : Word) : ℕ → List TupleReply
   | 0 => []
   | t+1 =>
     let replies := cutTrace W f q X x t
     if replies.length < t then replies
     else match cutTeacher W X x (normalize W f X t (replies.map fun z => List.replicate q z)) with
       | none => replies
       | some z => replies++[z]

 theorem cutTrace_eq {i : ℕ} {L : Language} (W : WitnessPresentation i L)
     (f : TupleStudent) (q : ℕ) (X : List Word) (x : Word) (k : ℕ)
     (havoid : ∀ z ∈ fixedTrace W f q X k, X.getD z.1 [] ≠ x) :
     ∀ t ≤ k, cutTrace W f q X x t = fixedTrace W f q X t := by
   intro t
   induction t with
   | zero => intro ht; rfl
   | succ t ih =>
     intro ht
     rw [cutTrace, fixedTrace, ih (by omega)]
     split
     · rfl
     · cases hh : teacher W X (normalize W f X t ((fixedTrace W f q X t).map fun z => List.replicate q z)) with
       | none => rw [cutTeacher_none W X x _ hh]
       | some z =>
         have hz : z ∈ fixedTrace W f q X (t+1) := by
           simp [fixedTrace,hh,show ¬ (fixedTrace W f q X t).length < t by assumption]
         have hx := havoid z (trace_mem_mono W f q X ht z hz)
         rw [cutTeacher_some W X x _ z hh hx]

 theorem teacher_none_covers {i : ℕ} {L : Language} (W : WitnessPresentation i L)
     (X : List Word) (batch : List (List Word)) (j : ℕ) (hj : j < X.length)
     (hpos : ∃ w, ValidWitness W (X.getD j []) w) (h : teacher W X batch = none) :
     ∃ Y ∈ batch, ValidWitness W (X.getD j []) (Y.getD j [])  := by
   exact (teacher_terminal_iff_positive_coverage W X batch).mp h j hj hpos

 def CutAccepts {i : ℕ} {L : Language} (W : WitnessPresentation i L)
     (f : TupleStudent) (q k : ℕ) (X : List Word) (x : Word) (j : ℕ) : Prop :=
   ∃ t < k, ∃ Y ∈ normalize W f X t ((cutTrace W f q X x t).map fun z => List.replicate q z),
     ValidWitness W x (Y.getD j [])

 theorem cut_accept_sound {i : ℕ} {L : Language} (W : WitnessPresentation i L)
     (f : TupleStudent) (q k : ℕ) (X : List Word) (x : Word) (j : ℕ)
     (h : CutAccepts W f q k X x j) : x ∈ L := by
   obtain ⟨t,ht,Y,hY,hlen,hvalid⟩ := h
   exact (W.represents x).mpr ⟨Y.getD j [],hlen,hvalid⟩

 theorem cut_accept_complete {i : ℕ} {L : Language} (W : WitnessPresentation i L)
     (f : TupleStudent) (n k q : ℕ) (X : List Word) (x : Word) (j : ℕ)
     (hX : TupleShape n k X) (hj : j < X.length) (hxj : X.getD j [] = x)
     (hpos : ∃ w, ValidWitness W x w)
     (hfshape : TupleStudentShape W n k q f)
     (hwin : TupleStudentWins W n k q (normalize W f))
     (havoid : ∀ z ∈ fixedTrace W f q X k, X.getD z.1 [] ≠ x) :
     CutAccepts W f q k X x j := by
   obtain ⟨t,ht,hlen,hterm⟩ := terminal_before W f q X k (trace_short W f n k q X hX hfshape hwin)
   have hcover := teacher_none_covers W X
     (normalize W f X t ((fixedTrace W f q X t).map fun z => List.replicate q z)) j hj (hxj.symm ▸ hpos) hterm
   obtain ⟨Y,hY,hvalid⟩ := hcover
   refine ⟨t,ht,Y,?_,?_⟩
   · simpa only [cutTrace_eq W f q X x k havoid t (Nat.le_of_lt ht)] using hY
   · simpa only [hxj] using hvalid

 theorem good_pair_recognized {i : ℕ} {L : Language} (W : WitnessPresentation i L)
     (f : TupleStudent) (n k q : ℕ) (hk : 0 < k) (S : Finset Word) (x : Word)
     (hg : GoodPair W n k q f S x)
     (hfshape : TupleStudentShape W n k q f)
     (hwin : TupleStudentWins W n k q (normalize W f)) :
     ∃ j < (orderedInput S x).length, CutAccepts W f q k (orderedInput S x) x j := by
   classical
   obtain ⟨hcard,hS,hx,hnot,havoid⟩ := hg
   have hmem : x ∈ orderedInput S x := by simp [orderedInput]
   obtain ⟨j,hj,hget⟩ := List.mem_iff_getElem.mp hmem
   have hxj : (orderedInput S x).getD j [] = x := by rw [List.getD_eq_getElem _ _ hj,hget]
   have hX : TupleShape n k (orderedInput S x) := by
     constructor
     · simp only [orderedInput,Finset.length_sort,Finset.card_insert_of_notMem hnot,hcard]
       omega
     · intro a ha
       have hsa : a=x ∨ a ∈ S := by simpa [orderedInput] using ha
       rcases hsa with rfl | hsa
       · exact hx.1
       · exact (hS a hsa).1
   exact ⟨j,hj,cut_accept_complete W f n k q _ x j hX hj hxj hx.2 hfshape hwin havoid⟩

 theorem leastWitness_some_valid {i : ℕ} {L : Language} (W : WitnessPresentation i L)
     (a w : Word) (h : leastWitness W a = some w) : ValidWitness W a w := by
   classical
   have hm := List.mem_of_find?_eq_some (show _ = some w from h)
   have hp := List.find?_some (show _ = some w from h)
   exact ⟨(words_spec _ _).mp hm,of_decide_eq_true hp⟩

 theorem knownTeacher_eq_cut {i : ℕ} {L : Language} (W : WitnessPresentation i L)
     (X : List Word) (x : Word) (wit : Word → Word) (batch : List (List Word))
     (hknown : ∀ a ∈ X, a ≠ x → leastWitness W a = some (wit a)) :
     knownTeacher W X x wit batch = cutTeacher W X x batch := by
   classical
   have hpred : (List.range X.length).find? (fun j => decide
       (X.getD j [] ≠ x ∧ ¬ ∃ Y ∈ batch, ValidWitness W (X.getD j []) (Y.getD j []))) =
       (List.range X.length).find? (fun j => decide
       ((∃ z, ValidWitness W (X.getD j []) z) ∧
         ¬ ∃ Y ∈ batch, ValidWitness W (X.getD j []) (Y.getD j [])) && decide (X.getD j [] ≠ x)) := by
     apply List.find?_congr
     intro j hj
     have hjl : j < X.length := List.mem_range.mp hj
     have hm : X.getD j [] ∈ X := by rw [List.getD_eq_getElem _ _ hjl]; exact List.getElem_mem _
     by_cases he : X.getD j [] = x
     · simp only [he,ne_eq,not_true_eq_false,decide_false,Bool.and_false,and_false,false_and]
     · have hv := leastWitness_some_valid W _ _ (hknown _ hm he)
       have hp : ∃ z, ValidWitness W (X.getD j []) z := ⟨_,hv⟩
       simp only [he,hp,not_false_eq_true,decide_true,true_and,Bool.and_true,ne_eq]
   unfold knownTeacher cutTeacher
   rw [hpred]
   cases hh : (List.range X.length).find? (fun j => decide
       ((∃ z, ValidWitness W (X.getD j []) z) ∧
         ¬ ∃ Y ∈ batch, ValidWitness W (X.getD j []) (Y.getD j [])) && decide (X.getD j [] ≠ x)) with
   | none => rfl
   | some j =>
     have hjl : j < X.length := List.mem_range.mp (List.mem_of_find?_eq_some hh)
     have hm : X.getD j [] ∈ X := by rw [List.getD_eq_getElem _ _ hjl]; exact List.getElem_mem _
     have hn : X.getD j [] ≠ x := by
       have hb := List.find?_some hh
       exact of_decide_eq_true (Bool.and_eq_true_iff.mp hb).2
     simp only [Option.map_some,Option.bind_some,hknown _ hm hn]

 noncomputable def knownTrace {i : ℕ} {L : Language} (W : WitnessPresentation i L)
     (f : TupleStudent) (q : ℕ) (X : List Word) (x : Word) (wit : Word → Word) : ℕ → List TupleReply
   | 0 => []
   | t+1 =>
     let replies := knownTrace W f q X x wit t
     if replies.length < t then replies
     else match knownTeacher W X x wit (normalize W f X t (replies.map fun z => List.replicate q z)) with
       | none => replies
       | some z => replies++[z]

 theorem knownTrace_eq_cut {i : ℕ} {L : Language} (W : WitnessPresentation i L)
     (f : TupleStudent) (q : ℕ) (X : List Word) (x : Word) (wit : Word → Word)
     (hknown : ∀ a ∈ X, a ≠ x → leastWitness W a = some (wit a)) (t : ℕ) :
     knownTrace W f q X x wit t = cutTrace W f q X x t := by
   induction t with
   | zero => rfl
   | succ t ih =>
     simp only [knownTrace,cutTrace,ih,knownTeacher_eq_cut W X x wit _ hknown]

 theorem knownTeacher_wit_congr {i : ℕ} {L : Language} (W : WitnessPresentation i L)
     (X : List Word) (x : Word) (wit0 wit1 : Word → Word) (batch : List (List Word))
     (h : ∀ a ∈ X, a ≠ x → wit0 a=wit1 a) :
     knownTeacher W X x wit0 batch=knownTeacher W X x wit1 batch := by
   classical
   unfold knownTeacher
   cases hh : (List.range X.length).find? (fun j => decide
       (X.getD j [] ≠ x ∧ ¬ ∃ Y ∈ batch, ValidWitness W (X.getD j []) (Y.getD j []))) with
   | none => rfl
   | some j =>
     have hj : j < X.length := List.mem_range.mp (List.mem_of_find?_eq_some hh)
     have hm : X.getD j [] ∈ X := by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem _
     have hx : X.getD j [] ≠ x := by
       have hp : X.getD j [] ≠ x ∧ ¬ ∃ Y ∈ batch, ValidWitness W (X.getD j []) (Y.getD j []) := by
         simpa using List.find?_some hh
       exact hp.1
     simp only [Option.map_some,h _ hm hx]

end StudentTeacher976.Adaptivity.AdviceSemantic
end

section

set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.FiniteTupleRealization

 theorem normalize_eq {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (f g : TupleStudent) (X : List Word) (t : ℕ) (H : List (List TupleReply))
    (he : g X t H=f X t H) :
    normalize W g X t H=normalize W f X t H := by
  unfold normalize
  rw [he]

 theorem shape_transfer {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (n k q : ℕ) (f g : TupleStudent)
    (hshape : TupleStudentShape W n k q f)
    (he : ∀ X t H, TupleShape n k X → t<k → TupleHistoryShape W n k q t H →
      g X t H=f X t H)
    (hterm : ∀ X t H,k≤t → g X t H=[]) :
    TupleStudentShape W n k q g := by
  constructor
  · intro X t H hX ht hH
    rw [he X t H hX ht hH]
    exact hshape.1 X t H hX ht hH
  · intro X t H hX ht
    exact hterm X t H ht

 theorem wins_transfer {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (n k q : ℕ) (f g : TupleStudent)
    (hwin : TupleStudentWins W n k q (normalize W f))
    (he : ∀ X t H, TupleShape n k X → t<k → TupleHistoryShape W n k q t H →
      g X t H=f X t H) :
    TupleStudentWins W n k q (normalize W g) := by
  intro X H hX hH
  obtain ⟨t,ht,j,hj,hpass⟩ := hwin X H hX hH
  have hpref : TupleHistoryShape W n k q t (H.take t) := by
    refine ⟨?_,?_⟩
    · simp only [List.length_take,hH.1,Nat.min_eq_left ht.le]
    · intro B hB
      exact hH.2 B (List.mem_of_mem_take hB)
  refine ⟨t,ht,j,hj,?_⟩
  rw [normalize_eq W f g X t (H.take t) (he X t (H.take t) hX ht hpref)]
  exact hpass

 theorem trace_eq {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (n k q : ℕ) (f g : TupleStudent)
    (he : ∀ X t H, TupleShape n k X → t<k → TupleHistoryShape W n k q t H →
      g X t H=f X t H)
    (X : List Word) (hX : TupleShape n k X) (t : ℕ) (ht : t≤k) :
    fixedTrace W g q X t=fixedTrace W f q X t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hprev := ih (by omega)
    simp only [fixedTrace,hprev]
    by_cases hs : (fixedTrace W f q X t).length<t
    · simp only [if_pos hs]
    · simp only [if_neg hs]
      have hlen : (fixedTrace W f q X t).length=t := by
        have hle := AdviceSemantic.trace_le W f q X t
        omega
      let H := (fixedTrace W f q X t).map (fun z => List.replicate q z)
      have hH : TupleHistoryShape W n k q t H := by
        refine ⟨by simp [H,hlen],?_⟩
        intro B hB
        obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hB
        refine ⟨by simp,?_⟩
        intro z' hz'
        have heq : z'=z := (List.mem_replicate.mp hz').2
        subst z'
        exact (AdviceSemantic.trace_spec W f q n k X hX t).1 z hz
      rw [normalize_eq W f g X t H (he X t H hX (by omega) hH)]

end StudentTeacher976.Adaptivity.FiniteTupleRealization
end

section
set_option autoImplicit false
open QAdvFew.PoQOracle
namespace StudentTeacher976.Adaptivity

private def haltMachine (b : Bool) : OTM where
  k := 0
  g := 0
  δ := fun _ a c => (if b then 1 else 2, a, 1, c, 1)

private theorem haltMachine_result (b : Bool) (O : Oracle) (x : Word) :
    (haltMachine b).result O x 1 = some b := by
  cases b <;> rfl

private theorem altLen_const (lengths : List ℕ) (start : Bool) (P : Prop) :
    AvgPHETH.AltLen lengths start (fun _ => P) ↔ P := by
  induction lengths generalizing start with
  | nil => rfl
  | cons n ns ih =>
    cases start with
    | false =>
      simp only [AvgPHETH.AltLen, ih]
      constructor
      · intro h; exact h (List.replicate n false) (by simp)
      · exact fun h _ _ => h
    | true =>
      simp only [AvgPHETH.AltLen, ih]
      constructor
      · rintro ⟨w, hw, h⟩; exact h
      · intro h; exact ⟨List.replicate n false, by simp, h⟩

 theorem empty_mem_sigma (i : ℕ) : (∅ : Language) ∈ Sigma i := by
  refine ⟨haltMachine false, 1, List.replicate i 0, by simp, ?_, ?_⟩
  · intro s
    simpa using congrArg Option.isSome (haltMachine_result false (fun _ => false) s)
  · intro x
    simp only [Set.mem_empty_iff_false]
    have hres : ∀ ys : List Word,
        (haltMachine false).result (fun _ => false) (tup (x :: ys))
          ((1 : Polynomial ℕ).eval (tup (x :: ys)).length) = some true ↔ False := by
      intro ys
      simp [haltMachine_result]
    simp only [hres]
    exact (altLen_const _ true False).symm

 theorem univ_mem_sigma (i : ℕ) : (Set.univ : Language) ∈ Sigma i := by
  refine ⟨haltMachine true, 1, List.replicate i 0, by simp, ?_, ?_⟩
  · intro s
    simpa using congrArg Option.isSome (haltMachine_result true (fun _ => false) s)
  · intro x
    simp only [Set.mem_univ]
    have hres : ∀ ys : List Word,
        (haltMachine true).result (fun _ => false) (tup (x :: ys))
          ((1 : Polynomial ℕ).eval (tup (x :: ys)).length) = some true ↔ True := by
      intro ys
      simp [haltMachine_result]
    simp only [hres]
    exact (altLen_const _ true True).symm

private theorem bitOf_symOf (g : ℕ) (b : Bool) : OTM.bitOf (OTM.symOf g b) = some b := by
  cases b <;> rfl

theorem init_readBits (M : OTM) (x : Word) :
    OTM.readBits (M.init x).work (M.init x).whi = x := by
  classical
  have hmap : (List.range (x.length + 1)).map (fun j : ℕ => OTM.bitOf ((M.init x).work (j : ℤ))) =
      x.map some ++ [none] := by
    apply List.ext_getElem
    · simp
    · intro j hj1 hj2
      simp only [List.getElem_map, List.getElem_range]
      by_cases hj : j < x.length
      · rw [List.getElem_append_left (by simpa using hj), List.getElem_map]
        have hji : (j : ℤ) < x.length := by exact_mod_cast hj
        simp only [OTM.init, Int.natCast_nonneg, hji, and_self, if_true, Int.toNat_natCast]
        rw [List.getD_eq_getElem _ _ hj, bitOf_symOf]
      · have heq : j = x.length := by simp only [List.length_map, List.length_range] at hj1; omega
        subst j
        simp [OTM.init, OTM.bitOf, Fin.ext_iff, Nat.mod_eq_of_lt (show 2 < M.g + 3 by omega)]
  unfold OTM.readBits
  change ((List.map (fun j : ℤ => OTM.bitOf ((M.init x).work j))
      ((List.range ((x.length : ℤ) + 1).toNat).flatMap (fun j : ℕ => [(j : ℤ)]))).takeWhile
      (·.isSome)).reduceOption = x
  rw [← List.map_eq_flatMap, List.map_map]
  change (((List.range ((x.length : ℤ) + 1).toNat).map (fun j : ℕ => OTM.bitOf ((M.init x).work (j : ℤ)))).takeWhile
      (·.isSome)).reduceOption = x
  have hnat : ((x.length : ℤ) + 1).toNat = x.length + 1 := by omega
  rw [hnat, hmap]
  clear hmap hnat
  induction x with
  | nil => rfl
  | cons b x ih => simpa using congrArg (List.cons b) ih

private theorem haltMachine_output (b : Bool) (O : Oracle) (x : Word) :
    (haltMachine b).output O x 1 = x := by
  change OTM.readBits (Function.update ((haltMachine b).init x).work 0
      (((haltMachine b).init x).work 0)) (max (x.length : ℤ) 0) = x
  rw [Function.update_eq_self, max_eq_left (by omega)]
  exact init_readBits (haltMachine b) x

 theorem inFP_id (i : ℕ) : InFP i (fun x => x) := by
  refine ⟨fun _ => false, haltMachine true, 1, ?_, ?_⟩
  · simpa using empty_mem_sigma i
  · intro x
    constructor
    · simpa using congrArg Option.isSome (haltMachine_result true (fun _ => false) x)
    · simpa using haltMachine_output true (fun _ => false) x

end StudentTeacher976.Adaptivity
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity
open QAdvFew.PoQOracle Turing.MultiTapeTM

theorem pure_word_machine (f : Word → Word)
    (hf : ComputableTidilyInPolyTime f encBits encBits) (O : Oracle) :
    ∃ (M : OTM) (p : Polynomial ℕ), ∀ x : Word,
      M.result O x (p.eval x.length)=some ((f x).headD false) ∧
      M.output O x (p.eval x.length)=f x := by
  obtain ⟨M,hM⟩ := pure_function_native_realization f hf.computableInPolyTime
  obtain ⟨p,hp⟩ := hM O
  exact ⟨M,p,hp⟩

theorem pure_inFP (i : ℕ) (f : Word → Word)
    (hf : ComputableTidilyInPolyTime f encBits encBits) : InFP i f := by
  obtain ⟨M,p,hM⟩ := pure_word_machine f hf (fun _ => false)
  refine ⟨fun _ => false,M,p,by simpa using empty_mem_sigma i,?_⟩
  intro x
  exact ⟨by rw [(hM x).1]; rfl,(hM x).2⟩

end StudentTeacher976.Adaptivity
end

section
open StudentTeacher976.Adaptivity QAdvFew.PoQOracle Turing.MultiTapeTM
theorem solution (i : ℕ) (L : Language) (W : WitnessPresentation i L)
    (r q : ℕ → ℕ) (hr : AdmissibleRounds r) (hq : AdmissibleQueries q)
    (n k : ℕ) (hsize : k = resource r (n * k))
    (f : TupleStudent)
    (hshape : TupleStudentShape W n k (resource q (n * k)) f)
    (hsolve : TupleStudentWins W n k (resource q (n * k)) (normalize W f))
    (V : Finset Word) (hV : ∀ x ∈ V, x ∈ positiveInputs W n) (hcard : V.card = k) :
    ∃ x ∈ V, GoodPair W n k (resource q (n * k)) f (V.erase x) x := by
  classical
  let Q := resource q (n*k)
  have hqpos : 0<Q := by
    have h := hq.2.1 (max 1 (n*k)) (by omega)
    change 0<q (max 1 (n*k))
    omega
  obtain ⟨g,hg,he,hterm⟩ := uniform_realization_of_fixed_tuple_game i W n k Q f
  have hgshape := FiniteTupleRealization.shape_transfer W n k Q f g hshape he hterm
  have hgwin := FiniteTupleRealization.wins_transfer W n k Q f g hsolve he
  have hconst : AdmissibleQueries (fun _=>Q) := by
    refine ⟨pure_inFP 0 (fun _=>List.replicate Q true)
      (ComputableTidilyInPolyTime.const (List.replicate Q true)),?_,Polynomial.C Q,?_⟩
    · intro m hm
      change 1≤Q
      exact hqpos
    · simp
  obtain ⟨g',hg',hsim⟩ := uniform_normalized_single_query_simulation W g hg (fun _=>Q) hconst
  obtain ⟨hg'shape,hg'win,htrace⟩ := hsim n k hgshape hgwin
  have hone : AdmissibleQueries (fun _=>1) := by
    refine ⟨pure_inFP 0 (fun _=>[true]) (ComputableTidilyInPolyTime.const [true]),by simp,1,?_⟩
    simp
  obtain ⟨x,hx,hpair⟩ := good_pair_exists i L W r (fun _=>1) hr hone n k hsize
    g' hg' hg'shape hg'win V hV hcard
  have hX : TupleShape n k (orderedInput (V.erase x) x) := by
    rw [orderedInput,Finset.insert_erase hx]
    refine ⟨by simp [hcard],?_⟩
    intro y hy
    exact (hV y (by simpa using hy)).1
  have heq := FiniteTupleRealization.trace_eq W n k Q f g he _ hX k le_rfl
  have htrace' := htrace _ hX k le_rfl
  refine ⟨x,hx,?_⟩
  change GoodPair W n k 1 g' (V.erase x) x at hpair
  rcases hpair with ⟨hc,hS,hxpos,hnot,havoid⟩
  refine ⟨hc,hS,hxpos,hnot,?_⟩
  intro z hz
  apply havoid z
  rw [htrace']
  change z∈fixedTrace W g Q (orderedInput (V.erase x) x) k
  rw [heq]
  exact hz
end
