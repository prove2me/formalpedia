-- Prove2me | solution 2 for StudentTeacher976.Adaptivity.refuted_prefix_length_le_positive_coordinates
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T16:25:56.955121+00:00
-- url     : https://prove2.me/submissions/a821018f-86be-465f-ad8f-c01193cf502f

import Definitions.hex_82.hex_3c.Def_StudentTeacher976_Adaptivity_Witness
import Theorems.hex_cd.hex_cd.Thm_StudentTeacher976_Adaptivity_normalization_valid_coordinate_iff_pool_has_witness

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
open scoped Classical
namespace StudentTeacher976.Adaptivity.RefutedPrefixProgress
open NormalizationSemantic

private theorem shape_test {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (n k : ℕ) (X Y : List Word) (hX : TupleShape n k X)
    (hY : TupleShape (W.length.eval n) k Y) : TupleTest W X Y (X.length,[]) := by
  refine ⟨hY.1.trans hX.1.symm,?_,?_⟩
  · intro j hj
    have hXlen := hX.1
    have hYlen := hY.1
    have hjY : j<Y.length := by omega
    rw [hY.2 _ (by rw [List.getD_eq_getElem _ _ hjY];exact List.getElem_mem _),
      hX.2 _ (by rw [List.getD_eq_getElem _ _ hj];exact List.getElem_mem _)]
  · intro hj;omega

/-- Each completely refuted round supplies a fresh positive coordinate, for arbitrary
legal histories and arbitrary honest reply choices, not just the source's fixed teacher. -/
theorem bound {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (f : TupleStudent) (n k q : ℕ) (hq : 0<q)
    (hf : TupleStudentShape W n k q f) (X : List Word) (hX : TupleShape n k X)
    (t : ℕ) (ht : t≤k) (H : List (List TupleReply))
    (hH : TupleHistoryShape W n k q t H)
    (hrefute : ∀s,s<t → ∀j,j<q → ¬TupleTest W X
      ((normalize W f X s (H.take s)).getD j []) ((H.getD s []).getD j (0,[]))) :
    t≤((Finset.range X.length).filter fun j=>∃w,ValidWitness W (X.getD j []) w).card := by
  classical
  let z := fun s=>(H.getD s []).getD 0 (0,[])
  let Y := fun s=>(normalize W f X s (H.take s)).getD 0 []
  have hpref (s : ℕ) (hs : s<t) : TupleHistoryShape W n k q s (H.take s) := by
    refine ⟨by simp [List.length_take,hH.1,Nat.min_eq_left hs.le],?_⟩
    exact fun B hB=>hH.2 B (List.mem_of_mem_take hB)
  have hbatch (s : ℕ) (hs : s<t) :=
    (shape_normalize W f n k q hf).1 X s (H.take s) hX (by omega) (hpref s hs)
  have hYmem (s : ℕ) (hs : s<t) : Y s∈normalize W f X s (H.take s) := by
    dsimp [Y]
    rw [List.getD_eq_getElem _ _ (by rw [(hbatch s hs).1];exact hq)]
    exact List.getElem_mem _
  have hspec (s : ℕ) (hs : s<t) :
      (z s).1<X.length ∧ ValidWitness W (X.getD (z s).1 []) ((z s).2.getD (z s).1 []) ∧
        ¬ValidWitness W (X.getD (z s).1 []) ((Y s).getD (z s).1 []) := by
    have hbad := hrefute s hs 0 hq
    change ¬TupleTest W X (Y s) (z s) at hbad
    have hsh := shape_test W n k X (Y s) hX ((hbatch s hs).2 _ (hYmem s hs))
    have hh : ¬((z s).1<X.length →
        ValidWitness W (X.getD (z s).1 []) ((z s).2.getD (z s).1 []) →
        ValidWitness W (X.getD (z s).1 []) ((Y s).getD (z s).1 [])) := by
      exact fun h=>hbad ⟨hsh.1,hsh.2.1,h⟩
    simpa only [_root_.not_imp] using hh
  have history_member (r s : ℕ) (hr : r<t) (hs : s<t) (hrs : r<s) : z r∈(H.take s).flatten := by
    have hrH : r<H.length := by rw [hH.1];exact hr
    have hrT : r<(H.take s).length := by simp only [List.length_take,hH.1];omega
    have hB : H.getD r []∈H.take s := by
      rw [List.getD_eq_getElem H [] hrH]
      have hm : (H.take s)[r]'hrT∈H.take s := List.getElem_mem _
      simpa using hm
    have hlen : (H.getD r []).length=q := (hH.2 _ (List.mem_of_mem_take hB)).1
    refine List.mem_flatten.mpr ⟨H.getD r [],hB,?_⟩
    dsimp [z]
    rw [List.getD_eq_getElem (H.getD r []) (0,[]) (by rw [hlen];exact hq)]
    exact List.getElem_mem _
  have not_repeat (r s : ℕ) (hr : r<t) (hs : s<t) (hrs : r<s)
      (he : (z r).1=(z s).1) : False := by
    have hmem := hYmem s hs
    have hlen : (Y s).length=k := ((hbatch s hs).2 _ hmem).1
    have hjY : (z s).1<(Y s).length := by
      have hi := (hspec s hs).1
      have hXlen := hX.1
      omega
    apply (hspec s hs).2.2
    apply (normalization_valid_coordinate_iff_pool_has_witness W f X s (H.take s)
      (Y s) hmem (z s).1 hjY).mpr
    refine ⟨(z r).2.getD (z s).1 [],List.mem_append_left _
      (List.mem_map.mpr ⟨z r,history_member r s hr hs hrs,rfl⟩),?_⟩
    simpa only [he] using (hspec r hr).2.1
  have hinj : Set.InjOn (fun s=>(z s).1) (Finset.range t) := by
    intro r hr s hs he
    have hr' := Finset.mem_range.mp hr
    have hs' := Finset.mem_range.mp hs
    rcases lt_trichotomy r s with hrs|heq|hsr
    · exact False.elim (not_repeat r s hr' hs' hrs he)
    · exact heq
    · exact False.elim (not_repeat s r hs' hr' hsr he.symm)
  have hsub : ((Finset.range t).image fun s=>(z s).1)⊆
      (Finset.range X.length).filter fun j=>∃w,ValidWitness W (X.getD j []) w := by
    intro j hj
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hj
    have h := hspec s (Finset.mem_range.mp hs)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h.1,⟨(z s).2.getD (z s).1 [],h.2.1⟩⟩
  calc
    t=(Finset.range t).card := by simp
    _=((Finset.range t).image fun s=>(z s).1).card := (Finset.card_image_of_injOn hinj).symm
    _≤_ := Finset.card_le_card hsub
end StudentTeacher976.Adaptivity.RefutedPrefixProgress
end

section
open StudentTeacher976.Adaptivity
open scoped Classical
theorem solution {i : ℕ} {L : Language} (W : WitnessPresentation i L)
    (f : TupleStudent) (n k q : ℕ) (hq : 0<q)
    (hf : TupleStudentShape W n k q f) (X : List Word) (hX : TupleShape n k X)
    (t : ℕ) (ht : t≤k) (H : List (List TupleReply))
    (hH : TupleHistoryShape W n k q t H)
    (hrefute : ∀s,s<t → ∀j,j<q → ¬TupleTest W X
      ((normalize W f X s (H.take s)).getD j []) ((H.getD s []).getD j (0,[]))) :
    t≤((Finset.range X.length).filter fun j=>∃w,ValidWitness W (X.getD j []) w).card  := RefutedPrefixProgress.bound W f n k q hq hf X hX t ht H hH hrefute
end
