-- Prove2me | solution 1 for StudentTeacher976.Adaptivity.normalized_tuple_single_query_simulation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T03:49:33.328995+00:00
-- url     : https://prove2.me/submissions/460705b8-6cbc-4465-8521-b2dfec5de9b2

import Definitions.hex_82.hex_3c.Def_StudentTeacher976_Adaptivity_Witness
import Definitions.hex_2e.hex_ab.Def_StudentTeacher976_Adaptivity_Teacher
import Theorems.hex_be.hex_84.Thm_StudentTeacher976_Adaptivity_normalization_synchronizes_witness_coverage
import Theorems.hex_b5.hex_b4.Thm_StudentTeacher976_Adaptivity_normalized_teacher_response_singleton

set_option autoImplicit false

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.NormalizationSemantic

 def pool (f : TupleStudent) (X : List Word) (t : ℕ) (H : List (List TupleReply)) (j : ℕ) : List Word :=
   (H.flatten.map fun z => z.2.getD j []) ++ ((f X t H).map fun Z => Z.getD j [])
 noncomputable def selected {i : ℕ} {L : Language} (W : WitnessPresentation i L) (a : Word) (pool : List Word) (fallback : Word) : Word := by
   classical
   exact (pool.find? fun w => decide (ValidWitness W a w)).getD fallback
 noncomputable def row {i : ℕ} {L : Language} (W : WitnessPresentation i L) (f : TupleStudent)
     (X : List Word) (t : ℕ) (H : List (List TupleReply)) (Y : List Word) : List Word :=
   Y.mapIdx fun j y => selected W (X.getD j []) (pool f X t H j) y
 theorem normalize_eq {i : ℕ} {L : Language} (W : WitnessPresentation i L) (f : TupleStudent)
     (X : List Word) (t : ℕ) (H : List (List TupleReply)) :
     normalize W f X t H = (f X t H).map (row W f X t H) := rfl
 theorem selected_cases {i : ℕ} {L : Language} (W : WitnessPresentation i L) (a : Word) (l : List Word) (fallback : Word) :
     selected W a l fallback = fallback ∨ ValidWitness W a (selected W a l fallback) := by
   classical
   unfold selected
   cases hh : l.find? (fun w => decide (ValidWitness W a w)) with
   | none => exact Or.inl rfl
   | some w =>
     right
     simpa only [Option.getD_some] using (show ValidWitness W a w by simpa using List.find?_some hh)
 theorem selected_valid {i : ℕ} {L : Language} (W : WitnessPresentation i L) (a : Word) (l : List Word) (fallback : Word)
     (h : ∃ w ∈ l, ValidWitness W a w) : ValidWitness W a (selected W a l fallback) := by
   classical
   have hs : (l.find? (fun w => decide (ValidWitness W a w))).isSome := by simpa [List.find?_isSome] using h
   obtain ⟨w,hw⟩ := Option.isSome_iff_exists.mp hs
   unfold selected
   rw [hw]
   simpa using List.find?_some hw
 theorem row_length {i : ℕ} {L : Language} (W : WitnessPresentation i L) (f : TupleStudent)
     (X : List Word) (t : ℕ) (H : List (List TupleReply)) (Y : List Word) :
     (row W f X t H Y).length = Y.length := by simp [row]
 theorem row_getD {i : ℕ} {L : Language} (W : WitnessPresentation i L) (f : TupleStudent)
     (X : List Word) (t : ℕ) (H : List (List TupleReply)) (Y : List Word) (j : ℕ) (hj : j < Y.length) :
     (row W f X t H Y).getD j [] = selected W (X.getD j []) (pool f X t H j) (Y.getD j []) := by
   rw [List.getD_eq_getElem _ _ (by simpa only [row_length] using hj),List.getD_eq_getElem Y [] hj]
   simp [row]
 theorem test_mono {i : ℕ} {L : Language} (W : WitnessPresentation i L) (f : TupleStudent)
     (X : List Word) (t : ℕ) (H : List (List TupleReply)) (Y : List Word) (hY : Y ∈ f X t H) (z : TupleReply)
     (h : TupleTest W X Y z) : TupleTest W X (row W f X t H Y) z := by
   have hlen := h.1
   refine ⟨(row_length W f X t H Y).trans h.1,?_,?_⟩
   · intro j hj
     rw [row_getD W f X t H Y j (by omega)]
     rcases selected_cases W (X.getD j []) (pool f X t H j) (Y.getD j []) with he | hv
     · rw [he]
       exact h.2.1 j hj
     · exact hv.1
   · intro hj hz
     rw [row_getD W f X t H Y z.1 (by omega)]
     apply selected_valid
     refine ⟨Y.getD z.1 [],?_,h.2.2 hj hz⟩
     exact List.mem_append_right _ (List.mem_map.mpr ⟨Y,hY,rfl⟩)

 theorem wins_normalize {i : ℕ} {L : Language} (W : WitnessPresentation i L) (f : TupleStudent)
     (n k q : ℕ) (hshape : TupleStudentShape W n k q f) (hwin : TupleStudentWins W n k q f) :
     TupleStudentWins W n k q (normalize W f) := by
   intro X H hX hH
   obtain ⟨t,ht,j,hj,hraw⟩ := hwin X H hX hH
   have hHp : TupleHistoryShape W n k q t (H.take t) := by
     refine ⟨by simp [List.length_take,hH.1,Nat.min_eq_left (Nat.le_of_lt ht)],?_⟩
     exact fun B hB => hH.2 B (List.mem_of_mem_take hB)
   have hlen : (f X t (H.take t)).length = q := (hshape.1 X t (H.take t) hX ht hHp).1
   have hjf : j < (f X t (H.take t)).length := by omega
   have hmem : (f X t (H.take t)).getD j [] ∈ f X t (H.take t) := by
     rw [List.getD_eq_getElem _ _ hjf]
     exact List.getElem_mem _
   refine ⟨t,ht,j,hj,?_⟩
   have he : (normalize W f X t (H.take t)).getD j [] = row W f X t (H.take t) ((f X t (H.take t)).getD j []) := by
     rw [normalize_eq,List.getD_eq_getElem _ _ (by simpa using hjf),List.getElem_map,List.getD_eq_getElem _ _ hjf]
   rw [he]
   exact test_mono W f X t (H.take t) _ hmem _ hraw

 theorem shape_normalize {i : ℕ} {L : Language} (W : WitnessPresentation i L) (f : TupleStudent)
     (n k q : ℕ) (hshape : TupleStudentShape W n k q f) : TupleStudentShape W n k q (normalize W f) := by
   constructor
   · intro X t H hX ht hH
     obtain ⟨hlen,hYs⟩ := hshape.1 X t H hX ht hH
     constructor
     · simpa only [normalize_eq,List.length_map] using hlen
     · intro Y' hY'
       rw [normalize_eq] at hY'
       obtain ⟨Y,hY,rfl⟩ := List.mem_map.mp hY'
       have hys := hYs Y hY
       have hYlen := hys.1
       have hXlen := hX.1
       have hraw : TupleTest W X Y (X.length,[]) := by
         refine ⟨hys.1.trans hX.1.symm,?_,?_⟩
         · intro j hj
           have hjY : j < Y.length := by omega
           have hya : Y.getD j [] ∈ Y := by rw [List.getD_eq_getElem _ _ hjY]; exact List.getElem_mem _
           have hxa : X.getD j [] ∈ X := by rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem _
           rw [hys.2 _ hya,hX.2 _ hxa]
         · intro h; omega
       have htest := test_mono W f X t H Y hY _ hraw
       refine ⟨(row_length W f X t H Y).trans hys.1,?_⟩
       intro a ha
       obtain ⟨j,hj,he⟩ := List.mem_iff_getElem.mp ha
       have hjX : j < X.length := by rw [row_length,hys.1] at hj; omega
       have hxa : X.getD j [] ∈ X := by rw [List.getD_eq_getElem _ _ hjX]; exact List.getElem_mem _
       have hja := htest.2.1 j hjX
       rw [List.getD_eq_getElem _ _ hj,he,hX.2 _ hxa] at hja
       exact hja
   · intro X t H hX ht
     rw [normalize_eq,hshape.2 X t H hX ht,List.map_nil]

end StudentTeacher976.Adaptivity.NormalizationSemantic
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
namespace StudentTeacher976.Adaptivity.SingleQueryNormalization
open NormalizationSemantic

def liftHistory (q : ℕ) (H : List (List TupleReply)) : List (List TupleReply) :=
  H.map fun B => List.replicate q (B.getD 0 (0,[]))
noncomputable def compress {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (f : TupleStudent) (q : ℕ) : TupleStudent :=
  fun X t H => (normalize W f X t (liftHistory q H)).take 1

private theorem lift_shape {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (n k q t : ℕ) (H : List (List TupleReply))
    (hH : TupleHistoryShape W n k 1 t H) :
    TupleHistoryShape W n k q t (liftHistory q H) := by
  refine ⟨by simpa [liftHistory] using hH.1,?_⟩
  intro B hB
  change B∈H.map (fun C => List.replicate q (C.getD 0 (0,[]))) at hB
  obtain ⟨C,hC,rfl⟩ := List.mem_map.mp hB
  obtain ⟨z,rfl⟩ := List.length_eq_one_iff.mp (hH.2 C hC).1
  refine ⟨by simp,?_⟩
  intro z' hz'
  have hz : z'=z := by simpa using (List.mem_replicate.mp hz').2
  subst z'
  exact (hH.2 [z] hC).2 z (by simp)

private theorem lift_take (q : ℕ) (H : List (List TupleReply)) (t : ℕ) :
    liftHistory q (H.take t)=(liftHistory q H).take t := by
  simp [liftHistory,List.map_take]

private theorem first_row (B : List (List Word)) (q : ℕ) (hlen : B.length=q)
    (hq : 0<q) : ∃ Y,Y∈B ∧ B.take 1=[Y] := by
  cases B with
  | nil => simp at hlen; omega
  | cons Y B => exact ⟨Y,by simp,by simp⟩

private theorem batch_test {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (f : TupleStudent) (X : List Word) (t : ℕ) (H : List (List TupleReply))
    (hs : ∀ U∈f X t H,U.length=X.length)
    (Y V : List Word) (hY : Y∈normalize W f X t H)
    (hV : V∈normalize W f X t H) (z : TupleReply)
    (hVshape : TupleTest W X V (X.length,[])) (hYtest : TupleTest W X Y z) :
    TupleTest W X V z := by
  refine ⟨hVshape.1,hVshape.2.1,?_⟩
  intro hj hz
  apply (normalization_synchronizes_witness_coverage W f X t H hs z.1 hj V hV).mpr
  exact ⟨Y,hY,hYtest.2.2 hj hz⟩

private theorem tuple_test_shape {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (n k : ℕ) (X Y : List Word) (hX : TupleShape n k X)
    (hY : TupleShape (W.length.eval n) k Y) : TupleTest W X Y (X.length,[]) := by
  refine ⟨hY.1.trans hX.1.symm,?_,?_⟩
  · intro j hj
    have hlenX := hX.1
    have hlenY := hY.1
    have hjY : j<Y.length := by omega
    rw [hY.2 _ (by rw [List.getD_eq_getElem _ _ hjY];exact List.getElem_mem _),
      hX.2 _ (by rw [List.getD_eq_getElem _ _ hj];exact List.getElem_mem _)]
  · intro hj; omega

theorem shape {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (f : TupleStudent) (n k q : ℕ) (hq : 0<q)
    (hs : TupleStudentShape W n k q f) :
    TupleStudentShape W n k 1 (compress W f q) := by
  constructor
  · intro X t H hX ht hH
    have h := (shape_normalize W f n k q hs).1 X t (liftHistory q H) hX ht
      (lift_shape W n k q t H hH)
    obtain ⟨Y,hY,he⟩ := first_row _ q h.1 hq
    change ((normalize W f X t (liftHistory q H)).take 1).length=1 ∧
      ∀ V∈(normalize W f X t (liftHistory q H)).take 1,TupleShape (W.length.eval n) k V
    rw [he]
    refine ⟨by simp,?_⟩
    intro V hV
    have heq : V=Y := by simpa using hV
    subst V
    exact h.2 Y hY
  · intro X t H hX ht
    change (normalize W f X t (liftHistory q H)).take 1=[]
    rw [(shape_normalize W f n k q hs).2 X t _ hX ht]
    rfl

theorem wins {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (f : TupleStudent) (n k q : ℕ) (hq : 0<q)
    (hs : TupleStudentShape W n k q f)
    (hw : TupleStudentWins W n k q (normalize W f)) :
    TupleStudentWins W n k 1 (compress W f q) := by
  intro X H hX hH
  obtain ⟨t,ht,j,hj,hpass⟩ := hw X (liftHistory q H) hX (lift_shape W n k q k H hH)
  have hpref : TupleHistoryShape W n k 1 t (H.take t) := by
    refine ⟨by simp [List.length_take,hH.1,Nat.min_eq_left ht.le],?_⟩
    exact fun B hB => hH.2 B (List.mem_of_mem_take hB)
  have hlift := lift_shape W n k q t (H.take t) hpref
  have hraw := hs.1 X t (liftHistory q (H.take t)) hX ht hlift
  have hn := (shape_normalize W f n k q hs).1 X t (liftHistory q (H.take t)) hX ht hlift
  obtain ⟨Y,hY,he⟩ := first_row _ q hn.1 hq
  have hjB : j<(normalize W f X t (liftHistory q (H.take t))).length := by omega
  have hmem : (normalize W f X t (liftHistory q (H.take t))).getD j [] ∈
      normalize W f X t (liftHistory q (H.take t)) := by
    rw [List.getD_eq_getElem _ _ hjB];exact List.getElem_mem _
  have htH : t<H.length := by rw [hH.1];exact ht
  obtain ⟨z,hz⟩ := List.length_eq_one_iff.mp (hH.2 (H.getD t []) (by
    rw [List.getD_eq_getElem H [] htH];exact List.getElem_mem _)).1
  have hreply : ((liftHistory q H).getD t []).getD j (0,[]) = z := by
    have htL : t<(liftHistory q H).length := by simpa [liftHistory] using htH
    rw [List.getD_eq_getElem (liftHistory q H) [] htL]
    simp only [liftHistory,List.getElem_map]
    have hget : H[t]=[z] := by simpa only [List.getD_eq_getElem H [] htH] using hz
    rw [hget]
    simp only [List.getD_cons_zero]
    rw [List.getD_eq_getElem _ _ (by simpa using hj)]
    simp
  rw [←lift_take] at hpass
  rw [hreply] at hpass
  refine ⟨t,ht,0,by omega,?_⟩
  change TupleTest W X (((normalize W f X t (liftHistory q (H.take t))).take 1).getD 0 [])
    ((H.getD t []).getD 0 (0,[]))
  rw [he,hz]
  simp only [List.getD_cons_zero]
  exact batch_test W f X t (liftHistory q (H.take t))
    (fun U hU => (hraw.2 U hU).1.trans hX.1.symm) _ Y hmem hY z
    (tuple_test_shape W n k X Y hX (hn.2 Y hY)) hpass
end StudentTeacher976.Adaptivity.SingleQueryNormalization
end

section
set_option autoImplicit false
namespace StudentTeacher976.Adaptivity.SingleQueryNormalization
open NormalizationSemantic

private theorem history_in_lift {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (n k t q : ℕ) (hq : 0<q) (H : List (List TupleReply))
    (hH : TupleHistoryShape W n k 1 t H) :
    ∀ z∈H.flatten,z∈(liftHistory q H).flatten := by
  intro z hz
  obtain ⟨B,hB,hz⟩ := List.mem_flatten.mp hz
  obtain ⟨w,hw⟩ := List.length_eq_one_iff.mp (hH.2 B hB).1
  have hzw : z=w := by simpa [hw] using hz
  subst z
  refine List.mem_flatten.mpr ⟨List.replicate q w,?_,by simp [hq.ne']⟩
  apply List.mem_map.mpr
  exact ⟨B,hB,by simp [hw]⟩

private theorem retains_history {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (f : TupleStudent) (X : List Word) (t : ℕ) (H : List (List TupleReply))
    (hs : ∀ U∈f X t H,U.length=X.length) (Y : List Word)
    (hY : Y∈normalize W f X t H) (j : ℕ) (hj : j<X.length)
    (z : TupleReply) (hz : z∈H.flatten)
    (hv : ValidWitness W (X.getD j []) (z.2.getD j [])) :
    ValidWitness W (X.getD j []) (Y.getD j []) := by
  rw [normalize_eq] at hY
  obtain ⟨U,hU,rfl⟩ := List.mem_map.mp hY
  rw [row_getD W f X t H U j (by rw [hs U hU];exact hj)]
  exact selected_valid W _ _ _ ⟨z.2.getD j [],List.mem_append_left _
    (List.mem_map.mpr ⟨z,hz,rfl⟩),hv⟩

private theorem selected_reflect {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (a : Word) (l : List Word) (fallback : Word)
    (h : ∀ w∈l,ValidWitness W a w → ValidWitness W a fallback)
    (hv : ValidWitness W a (selected W a l fallback)) : ValidWitness W a fallback := by
  classical
  unfold selected at hv
  cases hf : l.find? (fun w => decide (ValidWitness W a w)) with
  | none => simpa only [hf,Option.getD_none] using hv
  | some w => exact h w (List.mem_of_find?_eq_some hf) (by simpa using List.find?_some hf)

private theorem teacher_coverage_eq {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (X : List Word) (B C : List (List Word))
    (hc : ∀ j<X.length,(∃Y∈B,ValidWitness W (X.getD j []) (Y.getD j [])) ↔
      ∃Y∈C,ValidWitness W (X.getD j []) (Y.getD j [])) : teacher W X B=teacher W X C := by
  classical
  have hf : ((List.range X.length).find? fun j => decide
      ((∃z,ValidWitness W (X.getD j []) z) ∧ ¬∃Y∈B,ValidWitness W (X.getD j []) (Y.getD j []))) =
    ((List.range X.length).find? fun j => decide
      ((∃z,ValidWitness W (X.getD j []) z) ∧ ¬∃Y∈C,ValidWitness W (X.getD j []) (Y.getD j []))) := by
    apply List.find?_congr
    intro j hj
    exact decide_eq_decide.mpr (and_congr Iff.rfl (not_congr (hc j (List.mem_range.mp hj))))
  unfold teacher
  rw [hf]

private theorem compress_response {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (f : TupleStudent) (n k q : ℕ) (hq : 0<q)
    (hs : TupleStudentShape W n k q f)
    (X : List Word) (t : ℕ) (H : List (List TupleReply))
    (hX : TupleShape n k X) (ht : t<k) (hH : TupleHistoryShape W n k 1 t H) :
    teacher W X (normalize W (compress W f q) X t H)=
      teacher W X (normalize W f X t (liftHistory q H)) := by
  classical
  have hL : TupleHistoryShape W n k q t (liftHistory q H) := by
    refine ⟨by simpa [liftHistory] using hH.1,?_⟩
    intro B hB
    change B∈H.map (fun C => List.replicate q (C.getD 0 (0,[]))) at hB
    obtain ⟨C,hC,rfl⟩ := List.mem_map.mp hB
    obtain ⟨z,rfl⟩ := List.length_eq_one_iff.mp (hH.2 C hC).1
    refine ⟨by simp,?_⟩
    intro z' hz'
    have heq : z'=z := by simpa using (List.mem_replicate.mp hz').2
    subst z'
    exact (hH.2 [z] hC).2 z (by simp)
  have hr := hs.1 X t (liftHistory q H) hX ht hL
  have hn := (shape_normalize W f n k q hs).1 X t (liftHistory q H) hX ht hL
  have hnonempty : normalize W f X t (liftHistory q H)≠[] := by
    intro he;rw [he] at hn;simpa using hq.ne' hn.1.symm
  obtain ⟨Y,B,he⟩ := List.exists_cons_of_ne_nil hnonempty
  have hY : Y∈normalize W f X t (liftHistory q H) := by rw [he];simp
  have hcomp : compress W f q X t H=[Y] := by simp [compress,he]
  have hlenY : Y.length=X.length := (hn.2 Y hY).1.trans hX.1.symm
  have hrawshape : ∀U∈f X t (liftHistory q H),U.length=X.length :=
    fun U hU => (hr.2 U hU).1.trans hX.1.symm
  have hc : ∀j<X.length,(∃Z∈normalize W (compress W f q) X t H,
      ValidWitness W (X.getD j []) (Z.getD j [])) ↔
      ∃Z∈[Y],ValidWitness W (X.getD j []) (Z.getD j []) := by
    intro j hj
    rw [normalize_eq,hcomp]
    simp only [List.map_cons,List.map_nil,List.mem_singleton,exists_eq_left]
    rw [row_getD W (compress W f q) X t H Y j (by omega)]
    constructor
    · apply selected_reflect
      intro w hw hv
      unfold pool at hw
      rw [hcomp] at hw
      rcases List.mem_append.mp hw with hw | hw
      · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hw
        exact retains_history W f X t (liftHistory q H) hrawshape Y hY j hj z
          (history_in_lift W n k t q hq H hH z hz) hv
      · have heq : w=Y.getD j [] := by simpa using hw
        simpa only [heq] using hv
    · intro hv
      apply selected_valid
      refine ⟨Y.getD j [],?_,hv⟩
      unfold pool
      rw [hcomp]
      exact List.mem_append_right _ (by simp)
  exact (teacher_coverage_eq W X _ [Y] hc).trans
    (normalized_teacher_response_singleton W f X t (liftHistory q H) hrawshape Y hY).symm

theorem trace_eq {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (f : TupleStudent) (n k q : ℕ) (hq : 0<q)
    (hs : TupleStudentShape W n k q f)
    (X : List Word) (hX : TupleShape n k X) (t : ℕ) (ht : t≤k) :
    fixedTrace W (compress W f q) 1 X t=fixedTrace W f q X t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hprev := ih (by omega)
    simp only [fixedTrace,hprev]
    by_cases hshort : (fixedTrace W f q X t).length<t
    · simp only [if_pos hshort]
    · simp only [if_neg hshort]
      have hlen : (fixedTrace W f q X t).length=t := by
        have := AdviceSemantic.trace_le W f q X t
        omega
      let H := (fixedTrace W f q X t).map fun z => List.replicate 1 z
      have hH : TupleHistoryShape W n k 1 t H := by
        refine ⟨by simp [H,hlen],?_⟩
        intro B hB
        obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hB
        refine ⟨by simp,?_⟩
        intro z' hz'
        have heq : z'=z := (List.mem_replicate.mp hz').2
        subst z'
        exact (AdviceSemantic.trace_spec W f q n k X hX t).1 z hz
      have he := compress_response W f n k q hq hs X t H hX (by omega) hH
      have hrep : liftHistory q H=(fixedTrace W f q X t).map fun z=>List.replicate q z := by
        simp [liftHistory,H,List.map_map]
      rw [hrep] at he
      rw [he]

/-- Semantic one-query simulation of the source's normalized tuple game at fixed sizes.
The result includes all legal histories and equality of the actual fixed-teacher traces. -/
theorem simulation {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (f : TupleStudent) (n k q : ℕ) (hq : 0<q)
    (hs : TupleStudentShape W n k q f)
    (hw : TupleStudentWins W n k q (normalize W f)) :
    ∃g : TupleStudent,TupleStudentShape W n k 1 g ∧
      TupleStudentWins W n k 1 (normalize W g) ∧
      ∀X,TupleShape n k X → ∀t,t≤k → fixedTrace W g 1 X t=fixedTrace W f q X t := by
  refine ⟨compress W f q,shape W f n k q hq hs,?_,?_⟩
  · exact wins_normalize W _ n k 1 (shape W f n k q hq hs) (wins W f n k q hq hs hw)
  · exact fun X hX t ht=>trace_eq W f n k q hq hs X hX t ht
end StudentTeacher976.Adaptivity.SingleQueryNormalization
end

section
open StudentTeacher976.Adaptivity
theorem solution {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (f : TupleStudent) (n k q : ℕ) (hq : 0<q)
    (hs : TupleStudentShape W n k q f)
    (hw : TupleStudentWins W n k q (normalize W f)) :
    ∃g : TupleStudent,TupleStudentShape W n k 1 g ∧
      TupleStudentWins W n k 1 (normalize W g) ∧
      ∀X,TupleShape n k X → ∀t,t≤k → fixedTrace W g 1 X t=fixedTrace W f q X t := SingleQueryNormalization.simulation W f n k q hq hs hw
end
