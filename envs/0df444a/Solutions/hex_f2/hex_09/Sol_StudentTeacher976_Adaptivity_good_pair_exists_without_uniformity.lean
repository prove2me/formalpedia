-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.good_pair_exists_without_uniformity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:16:31.915399+00:00
-- url     : https://prove2.me/submissions/04a39617-11fa-42eb-aee7-1a8035965d2b

import Definitions.hex_2e.hex_ab.Def_StudentTeacher976_Adaptivity_Teacher
import Theorems.hex_7b.hex_eb.Thm_StudentTeacher976_Adaptivity_uniform_realization_of_fixed_tuple_game
import Theorems.hex_14.hex_79.Thm_StudentTeacher976_Adaptivity_good_pair_exists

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

theorem trace_short {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (f : TupleStudent) (n k q : ℕ) (X : List Word) (hX : TupleShape n k X)
    (hfshape : TupleStudentShape W n k q f)
    (hwin : TupleStudentWins W n k q (normalize W f)) :
    (fixedTrace W f q X k).length < k := by
  classical
  have hle := trace_le W f q X k
  by_contra! hnot
  have hlen : (fixedTrace W f q X k).length = k := by omega
  let Z := fixedTrace W f q X k
  let H := Z.map fun z => List.replicate q z
  have hspec := trace_spec W f q n k X hX k
  have hshape : TupleHistoryShape W n k q k H := by
    refine ⟨by simp [H, Z, hlen], ?_⟩
    intro B hB
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hB
    refine ⟨by simp, ?_⟩
    intro z' hz'
    have : z' = z := (List.mem_replicate.mp hz').2
    subst z'
    exact hspec.1 z hz
  obtain ⟨t, ht, j, hj, htest⟩ := hwin X H hX hshape
  have hpast : (Z.take t).map (fun z => List.replicate q z) = H.take t := by
    simp [H, List.map_take]
  have hteach := hspec.2 t (by omega)
  have hteacher := (teacher_spec W hX hteach).2
  have hpastshape : TupleHistoryShape W n k q t (H.take t) := by
    refine ⟨by simp [H, Z, hlen, Nat.min_eq_left (Nat.le_of_lt ht)], ?_⟩
    intro B hB
    exact hshape.2 B (List.mem_of_mem_take hB)
  have hflen : (normalize W f X t (H.take t)).length = q := by
    simpa [normalize] using (hfshape.1 X t (H.take t) hX ht hpastshape).1
  have hmem : (normalize W f X t (H.take t)).getD j [] ∈
      normalize W f X t (H.take t) := by
    rw [List.getD_eq_getElem _ _ (by omega)]
    exact List.getElem_mem _
  have hget : H.getD t [] = List.replicate q (Z.getD t (0, [])) := by
    have htz : t < Z.length := by simpa [Z, hlen] using ht
    rw [List.getD_eq_getElem _ _ (by simpa [H] using htz)]
    rw [List.getD_eq_getElem Z (0, []) htz]
    simp [H]
  have hreply : (H.getD t []).getD j (0, []) = Z.getD t (0, []) := by
    rw [hget, List.getD_replicate _ hj]
  apply hteacher ((normalize W f X t (H.take t)).getD j [])
  · simpa only [← hpast] using hmem
  · simpa only [hreply, ← hpast] using htest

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
     ∃ Y ∈ batch, ValidWitness W (X.getD j []) (Y.getD j []) := by
   classical
   by_contra hn
   have hex : ∃ a ∈ List.range X.length, (∃ z, ValidWitness W (X.getD a []) z) ∧
       ¬ ∃ Y ∈ batch, ValidWitness W (X.getD a []) (Y.getD a []) := ⟨j,List.mem_range.mpr hj,hpos,hn⟩
   have hs : ((List.range X.length).find? (fun a => decide
     ((∃ z, ValidWitness W (X.getD a []) z) ∧
       ¬ ∃ Y ∈ batch, ValidWitness W (X.getD a []) (Y.getD a [])))).isSome := by
     simpa [List.find?_isSome] using hex
   obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp hs
   have hjp : (∃ z, ValidWitness W (X.getD a []) z) ∧
       ¬ ∃ Y ∈ batch, ValidWitness W (X.getD a []) (Y.getD a []) := by
     simpa using List.find?_some ha
   obtain ⟨w,hw,hvalid⟩ := leastWitness_spec W hjp.1
   unfold teacher at h
   rw [ha] at h
   simp only [Option.bind_some,hw,Option.map_some] at h
   cases h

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

 noncomputable def knownTeacher {i : ℕ} {L : Language} (W : WitnessPresentation i L)
     (X : List Word) (x : Word) (wit : Word → Word) (batch : List (List Word)) : Option TupleReply := by
   classical
   exact ((List.range X.length).find? fun j => decide
     (X.getD j [] ≠ x ∧ ¬ ∃ Y ∈ batch, ValidWitness W (X.getD j []) (Y.getD j []))).map fun j =>
       (j,(List.range X.length).map fun h =>
         if h=j then wit (X.getD j []) else List.replicate (W.length.eval (X.getD h []).length) false)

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
open StudentTeacher976.Adaptivity

theorem solution (i : ℕ) (L : Language) (W : WitnessPresentation i L)
    (r q : ℕ → ℕ) (hr : AdmissibleRounds r) (hq : AdmissibleQueries q)
    (n k : ℕ) (hsize : k = resource r (n * k))
    (f : TupleStudent)
    (hshape : TupleStudentShape W n k (resource q (n * k)) f)
    (hsolve : TupleStudentWins W n k (resource q (n * k)) (normalize W f))
    (V : Finset Word) (hV : ∀ x ∈ V, x ∈ positiveInputs W n) (hcard : V.card = k) :
    ∃ x ∈ V, GoodPair W n k (resource q (n * k)) f (V.erase x) x := by
  classical
  obtain ⟨g,hg,he,hterm⟩ := uniform_realization_of_fixed_tuple_game i W n k
    (resource q (n*k)) f
  have hgshape := FiniteTupleRealization.shape_transfer W n k (resource q (n*k))
    f g hshape he hterm
  have hgwin := FiniteTupleRealization.wins_transfer W n k (resource q (n*k))
    f g hsolve he
  obtain ⟨x,hx,hpair⟩ := good_pair_exists i L W r q hr hq n k hsize
    g hg hgshape hgwin V hV hcard
  have hX : TupleShape n k (orderedInput (V.erase x) x) := by
    rw [orderedInput,Finset.insert_erase hx]
    refine ⟨by simp [hcard],?_⟩
    intro y hy
    exact (hV y (by simpa using hy)).1
  have htrace := FiniteTupleRealization.trace_eq W n k (resource q (n*k))
    f g he _ hX k le_rfl
  exact ⟨x,hx,by simpa only [GoodPair,htrace] using hpair⟩
end
