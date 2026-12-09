-- Prove2me | solution 1 for DynApproxIdx.Main.lemma_7_1
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-09T13:43:27.220791+00:00
-- url     : https://prove2.me/submissions/cf685d80-fedc-4e87-b4b4-19951958527e

import Mathlib
import Definitions.hex_ea.hex_a6.Def_PMEdits_Main_Strings
import Definitions.hex_04.hex_74.Def_DynApproxIdx_Main_Strings

open DynApproxIdx.Main PMEdits.Main

/-- A column records the actual symbols consumed by an alignment step. -/
private inductive EditCol where
  | del (x : ℕ)
  | ins (y : ℕ)
  | both (x y : ℕ)
  deriving DecidableEq

private abbrev Cols := List EditCol
private def firstLetters : EditCol → List ℕ
  | .del x | .both x _ => [x]
  | .ins _ => []
private def secondLetters : EditCol → List ℕ
  | .ins y | .both _ y => [y]
  | .del _ => []
private def matched : EditCol → Bool
  | .both x y => decide (x=y)
  | _ => false
private abbrev firstWord (l : Cols) := l.flatMap firstLetters
private abbrev secondWord (l : Cols) := l.flatMap secondLetters
private abbrev matchCount (l : Cols) := (l.filter matched).length
private abbrev edits (l : Cols) := (l.filter (fun c => !matched c)).length
private abbrev sameLetter (x : ℕ) := EditCol.both x x

private theorem score_snoc (a b : Cols) : edits (a++b) = edits a + edits b := by simp [edits]
private theorem match_snoc (a b : Cols) : matchCount (a++b) = matchCount a + matchCount b := by simp [matchCount]
private theorem column_bounds (l : Cols) :
    matchCount l ≤ (firstWord l).length ∧ (firstWord l).length ≤ matchCount l + edits l ∧
      (secondWord l).length ≤ matchCount l + edits l := by
  induction l with
  | nil => simp [matchCount,edits]
  | cons c l ih =>
    cases c with
    | del x | ins x =>
      simp [firstWord,secondWord,firstLetters,secondLetters,matched,matchCount,edits] at *; omega
    | both x y =>
      by_cases h : x=y <;>
        simp [firstWord,secondWord,firstLetters,secondLetters,matched,matchCount,edits,h] at * <;> omega

private def reads (f : ℤ → ℕ) (u : ℤ) : List ℕ → Prop
  | [] => True
  | x::xs => f u=x ∧ reads f (u+1) xs

private theorem reads_spec (f : ℤ → ℕ) (u : ℤ) (xs : List ℕ) :
    reads f u xs ↔ ∀ i : ℕ, ∀ h : i<xs.length, f (u+i)=xs[i] := by
  induction xs generalizing u with
  | nil => simp [reads]
  | cons x xs ih =>
    rw [reads,ih]
    constructor
    · rintro ⟨h,hs⟩ i hi
      cases i with
      | zero => simpa using h
      | succ i => simpa [add_assoc,add_comm,add_left_comm] using hs i (by simpa using hi)
    · intro H
      refine ⟨by simpa using (show f (u+((0:ℕ):ℤ))=x from H 0 (by simp)),?_⟩
      intro i hi
      simpa [add_assoc,add_comm,add_left_comm] using (show f (u+((i+1:ℕ):ℤ))=xs[i] from H (i+1) (by simpa using hi))

private theorem reads_chars (s : List ℕ) : reads (chars s) 0 s := by
  apply (reads_spec ..).mpr
  intro i hi
  simp [chars, List.getD_eq_getElem?_getD,hi]

private theorem word_unique (f : ℤ → ℕ) (x y : List ℕ) (h : x.length=y.length)
    (hx : reads f 0 x) (hy : reads f 0 y) : x=y := by
  apply List.ext_getElem h
  intro i h1 h2
  exact ((reads_spec ..).mp hx i h1).symm.trans ((reads_spec ..).mp hy i h2)

private theorem prepend_step (f g : ℤ → ℕ) (a b z : ℤ × ℤ) (A : List (ℤ × ℤ))
    (h : IsAlignment b.1 z.1 b.2 z.2 A) (hs : IsStep a b) :
    IsAlignment a.1 z.1 a.2 z.2 (a::A) ∧
      alnCost f g (a::A) = stepCost f g a b + alnCost f g A := by
  obtain ⟨hh,ht,hc⟩ := h
  cases A with
  | nil => simp at hh
  | cons c cs =>
    have he : c=b := by simpa using hh
    subst c
    exact ⟨⟨rfl,by simpa using ht,List.isChain_cons_cons.mpr ⟨hs,hc⟩⟩,rfl⟩

private theorem from_columns (f g : ℤ → ℕ) (l : Cols) (u v : ℤ)
    (hu : reads f u (firstWord l)) (hv : reads g v (secondWord l)) :
    ∃ A, IsAlignment u (u+(firstWord l).length) v (v+(secondWord l).length) A ∧ alnCost f g A = edits l := by
  induction l generalizing u v with
  | nil => exact ⟨[(u,v)],by simp [IsAlignment],rfl⟩
  | cons c l ih =>
    cases c with
    | del x =>
      obtain ⟨A,hA,hc⟩ := ih (u+1) v hu.2 hv
      have hh := prepend_step f g (u,v) (u+1,v) (u+1+(firstWord l).length,v+(secondWord l).length) A hA (Or.inl rfl)
      refine ⟨(u,v)::A,?_,?_⟩
      · simpa [firstWord,secondWord,firstLetters,secondLetters,add_assoc,add_comm,add_left_comm] using hh.1
      · rw [hh.2,hc]; simp [stepCost,matched,edits,Nat.add_comm]
    | ins y =>
      obtain ⟨A,hA,hc⟩ := ih u (v+1) hu hv.2
      have hh := prepend_step f g (u,v) (u,v+1) (u+(firstWord l).length,v+1+(secondWord l).length) A hA (Or.inr (Or.inl rfl))
      refine ⟨(u,v)::A,?_,?_⟩
      · simpa [firstWord,secondWord,firstLetters,secondLetters,add_assoc,add_comm,add_left_comm] using hh.1
      · rw [hh.2,hc]; simp [stepCost,matched,edits,Nat.add_comm]
    | both x y =>
      obtain ⟨A,hA,hc⟩ := ih (u+1) (v+1) hu.2 hv.2
      have hh := prepend_step f g (u,v) (u+1,v+1)
        (u+1+(firstWord l).length,v+1+(secondWord l).length) A hA (Or.inr (Or.inr rfl))
      refine ⟨(u,v)::A,?_,?_⟩
      · simpa [firstWord,secondWord,firstLetters,secondLetters,add_assoc,add_comm,add_left_comm] using hh.1
      · rw [hh.2,hc]; by_cases h : x=y <;> simp [stepCost,hu.1,hv.1,matched,edits,h,Nat.add_comm]

private theorem to_columns (f g : ℤ → ℕ) (a : ℤ × ℤ) (as : List (ℤ × ℤ)) (z : ℤ × ℤ)
    (last : (a::as).getLast? = some z) (hc : (a::as).IsChain IsStep) :
    ∃ l : Cols, reads f a.1 (firstWord l) ∧ reads g a.2 (secondWord l) ∧
      a.1+(firstWord l).length=z.1 ∧ a.2+(secondWord l).length=z.2 ∧
      edits l = alnCost f g (a::as) := by
  induction as generalizing a with
  | nil =>
    have he : a=z := by simpa using last
    subst z
    exact ⟨[],trivial,trivial,by simp [firstWord],by simp [secondWord],rfl⟩
  | cons b bs ih =>
    obtain ⟨hs,hc⟩ := List.isChain_cons_cons.mp hc
    obtain ⟨l,hf,hg,hl,hr,hcost⟩ := ih b (by simpa using last) hc
    have Hcost : alnCost f g (a::b::bs) = stepCost f g a b + alnCost f g (b::bs) := rfl
    rcases hs with rfl | rfl | rfl
    · refine ⟨.del (f a.1)::l,⟨rfl,hf⟩,hg,?_,hr,?_⟩
      · simpa [firstWord,firstLetters,add_assoc,add_comm,add_left_comm] using hl
      · rw [Hcost,←hcost]; simp [edits,matched,stepCost,Nat.add_comm]
    · refine ⟨.ins (g a.2)::l,hf,⟨rfl,hg⟩,hl,?_,?_⟩
      · simpa [secondWord,secondLetters,add_assoc,add_comm,add_left_comm] using hr
      · rw [Hcost,←hcost]; simp [edits,matched,stepCost,Nat.add_comm]
    · refine ⟨.both (f a.1) (g a.2)::l,⟨rfl,hf⟩,⟨rfl,hg⟩,?_,?_,?_⟩
      · simpa [firstWord,firstLetters,add_assoc,add_comm,add_left_comm] using hl
      · simpa [secondWord,secondLetters,add_assoc,add_comm,add_left_comm] using hr
      · rw [Hcost,←hcost]; by_cases h : f a.1=g a.2 <;> simp [edits,matched,stepCost,h,Nat.add_comm]

private theorem col_path (l : Cols) :
    ∃ A, IsAlignment 0 (firstWord l).length 0 (secondWord l).length A ∧
      alnCost (chars (firstWord l)) (chars (secondWord l)) A = edits l := by
  simpa using from_columns _ _ l 0 0 (reads_chars _) (reads_chars _)

private theorem ed_le_cols (l : Cols) : ed (firstWord l) (secondWord l) ≤ edits l :=
  Nat.sInf_le (col_path l)

private theorem optimal_cols (P X : List ℕ) :
    ∃ l : Cols, firstWord l = P ∧ secondWord l = X ∧ edits l = ed P X := by
  let d : Cols := (P.map EditCol.del) ++ X.map EditCol.ins
  have hd : firstWord d = P ∧ secondWord d = X := by
    constructor <;> simp [d,firstWord,secondWord,List.flatMap_map,firstLetters,secondLetters]
  have hnon : Set.Nonempty {c | ∃ A, IsAlignment 0 P.length 0 X.length A ∧ alnCost (chars P) (chars X) A = c} :=
    ⟨edits d,by change ∃ A, IsAlignment 0 P.length 0 X.length A ∧ _; simpa only [hd.1,hd.2] using col_path d⟩
  obtain ⟨A,h,hcost⟩ := Nat.sInf_mem hnon
  obtain ⟨hh,hl,hch⟩ := h
  cases A with
  | nil => simp at hh
  | cons a as =>
    have he : a=(0,0) := by simpa using hh
    subst a
    obtain ⟨l,hf,hg,hp,hx,hc⟩ := to_columns (chars P) (chars X) (0,0) as (P.length,X.length) hl hch
    have hpl : (firstWord l).length=P.length := by change (0:ℤ)+↑(firstWord l).length=↑P.length at hp; omega
    have hxl : (secondWord l).length=X.length := by change (0:ℤ)+↑(secondWord l).length=↑X.length at hx; omega
    exact ⟨l,word_unique _ _ _ hpl hf (reads_chars P),word_unique _ _ _ hxl hg (reads_chars X),hc.trans hcost⟩

/-- Replacing both subpaths by optimal ones gives the reverse inequality. -/
private theorem split_optimal (a b : Cols) (hmin : edits (a++b)=ed (firstWord (a++b)) (secondWord (a++b))) :
    ed (firstWord a) (secondWord a) + ed (firstWord b) (secondWord b) = edits (a++b) := by
  apply le_antisymm
  · rw [score_snoc]; exact Nat.add_le_add (ed_le_cols a) (ed_le_cols b)
  · obtain ⟨a',hpa,hxa,ha⟩ := optimal_cols (firstWord a) (secondWord a)
    obtain ⟨b',hpb,hxb,hb⟩ := optimal_cols (firstWord b) (secondWord b)
    have H := ed_le_cols (a'++b')
    simp only [List.flatMap_append,score_snoc,hpa,hpb,hxa,hxb,ha,hb] at H
    simpa only [hmin,List.flatMap_append] using H

private abbrev Interval71 := ℕ × ℕ
private abbrev Span := Interval71 × Interval71
private def spanAt (u v n : ℕ) : Span := ((u,u+n),(v,v+n))
private abbrev beforeSpan (a b : Span) := a.1.2 ≤ b.1.1 ∧ a.2.2 ≤ b.2.1
private abbrev mass71 (L : List Span) := (L.map fun z => ilen z.1).sum
/-- The nonempty diagonal run starts after exactly the indicated prefix of columns. -/
private def Witness (cs : Cols) (u v : ℕ) (z : Span) :=
  ∃ (pre : Cols) (word : List ℕ) (post : Cols), word ≠ [] ∧ cs = pre ++ word.map sameLetter ++ post ∧
    z = spanAt (u+(firstWord pre).length) (v+(secondWord pre).length) word.length

private theorem left_app (a b : Cols) : firstWord (a++b)=firstWord a++firstWord b := List.flatMap_append
private theorem right_app (a b : Cols) : secondWord (a++b)=secondWord a++secondWord b := List.flatMap_append
private theorem same_info (w : List ℕ) :
    firstWord (w.map sameLetter)=w ∧ secondWord (w.map sameLetter)=w ∧
    edits (w.map sameLetter)=0 ∧ matchCount (w.map sameLetter)=w.length := by
  induction w with
  | nil => decide
  | cons x w ih =>
    obtain ⟨hl,hr,he,hm⟩ := ih
    simpa [firstWord,secondWord,firstLetters,secondLetters,edits,matchCount,matched] using
      (show firstWord (List.map sameLetter w)=w ∧ secondWord (List.map sameLetter w)=w ∧
          edits (List.map sameLetter w)=0 ∧ matchCount (List.map sameLetter w)=w.length from ⟨hl,hr,he,hm⟩)

private theorem witness_bounds {cs : Cols} {u v : ℕ} {z : Span} (h : Witness cs u v z) :
    u ≤ z.1.1 ∧ v ≤ z.2.1 ∧ z.1.1 < z.1.2 ∧ z.2.1 < z.2.2 ∧
      z.1.2 ≤ u+(firstWord cs).length ∧ z.2.2 ≤ v+(secondWord cs).length := by
  obtain ⟨pre,w,post,hw,rfl,rfl⟩ := h
  have hp := List.length_pos_iff.mpr hw
  simp only [spanAt,left_app,right_app,(same_info w).1,(same_info w).2.1,List.length_append]
  omega

private theorem extend_witness (a cs b : Cols) (u v : ℕ) (z : Span)
    (h : Witness cs (u+(firstWord a).length) (v+(secondWord a).length) z) :
    Witness (a++cs++b) u v z := by
  obtain ⟨p,w,r,hn,rfl,hz⟩ := h
  refine ⟨a++p,w,r++b,hn,by simp [List.append_assoc],?_⟩
  simpa only [left_app,right_app,List.length_append,Nat.add_assoc] using hz

private theorem good_prefix (cs : Cols) :
    ∃ (w : List ℕ) (tail : Cols), cs=w.map sameLetter ++ tail ∧
      (tail=[] ∨ ∃ c r, tail=c::r ∧ matched c=false) := by
  induction cs with
  | nil => exact ⟨[],[],rfl,Or.inl rfl⟩
  | cons c cs ih =>
    by_cases h : matched c=true
    · have hsame : ∃ x, c=sameLetter x := by
        cases c with
        | del x | ins x => simp [matched] at h
        | both x y => have he : x=y := by simpa [matched] using h
                      exact ⟨x,by rw [he]⟩
      obtain ⟨x,rfl⟩ := hsame
      obtain ⟨w,r,h1,h2⟩ := ih
      exact ⟨x::w,r,by simp [h1],h2⟩
    · exact ⟨[],c::cs,rfl,Or.inr ⟨c,cs,rfl,by simpa using h⟩⟩

private def headSpans (u v : ℕ) (w : List ℕ) : List Span :=
  if w=[] then [] else [spanAt u v w.length]

private theorem head_info (u v : ℕ) (w : List ℕ) :
    (∀ z∈headSpans u v w, Witness (w.map sameLetter) u v z) ∧
    (headSpans u v w).Pairwise beforeSpan ∧ (headSpans u v w).length ≤ 1 ∧
    mass71 (headSpans u v w) = w.length ∧
    (w≠[] → ∃ z∈headSpans u v w, z.1=(u,u+w.length)) := by
  by_cases hw : w=[]
  · subst w; simp [headSpans,mass71]
  · simp only [headSpans,if_neg hw,List.mem_singleton,forall_eq,List.pairwise_singleton,List.length_singleton]
    refine ⟨⟨[],w,[],hw,by simp,by simp [firstWord,secondWord]⟩,trivial,by decide,?_,?_⟩
    · simp [mass71,spanAt,ilen]
    · intro _; exact ⟨_,rfl,rfl⟩

/-- Recover all runs within a single partition interval. Each bad column can open one more run. -/
private theorem runs (cs : Cols) (u v : ℕ) :
    ∃ L : List Span, (∀ z∈L, Witness cs u v z) ∧ L.Pairwise beforeSpan ∧
      L.length ≤ 1+edits cs ∧ mass71 L=matchCount cs ∧
      (edits cs=0 → (firstWord cs).length>0 → ∃ z∈L, z.1=(u,u+(firstWord cs).length)) := by
  obtain ⟨w,tail,hcs,hstop⟩ := good_prefix cs
  let F := headSpans u v w
  obtain ⟨hF,hFo,hFl,hFm,hFwhole⟩ := head_info u v w
  obtain ⟨hw1,hw2,hwe,hwm⟩ := same_info w
  rcases hstop with rfl | ⟨c,r,rfl,hc⟩
  · rw [List.append_nil] at hcs
    subst cs
    refine ⟨F,hF,hFo,by simpa only [hwe,Nat.add_zero] using hFl,hFm.trans hwm.symm,?_⟩
    intro _ H
    rw [hw1] at H ⊢
    exact hFwhole (List.length_pos_iff.mp H)
  · let a := w.map sameLetter ++ [c]
    have hsplit : cs=a++r := by simpa [a] using hcs
    have hsize : r.length < cs.length := by rw [hcs]; simp; omega
    have ha1 : w.length ≤ (firstWord a).length := by simp only [a,left_app,hw1,List.length_append]; omega
    have ha2 : w.length ≤ (secondWord a).length := by simp only [a,right_app,hw2,List.length_append]; omega
    obtain ⟨R,hR,hRo,hRl,hRm,_⟩ := runs r (u+(firstWord a).length) (v+(secondWord a).length)
    have hscore : edits cs = 1+edits r := by
      rw [hsplit,score_snoc]; simp [a,hwe,edits,hc]
    have hmatch : matchCount cs = w.length + matchCount r := by
      rw [hsplit,match_snoc]; simp [a,hwm,matchCount,hc]
    refine ⟨F++R,?_,List.pairwise_append.mpr ⟨hFo,hRo,?_⟩,?_,?_,by omega⟩
    · intro z hz
      rcases List.mem_append.mp hz with H|H
      · have K := extend_witness [] (w.map sameLetter) (c::r) u v z (by simpa [firstWord,secondWord] using hF z H)
        simpa only [List.nil_append,←hcs] using K
      · have K := extend_witness a r [] u v z (hR z H)
        simpa only [List.append_nil,←hsplit] using K
    · intro x hx y hy
      obtain ⟨_,_,_,_,hx1,hx2⟩ := witness_bounds (hF x hx)
      obtain ⟨hy1,hy2,_⟩ := witness_bounds (hR y hy)
      rw [hw1] at hx1; rw [hw2] at hx2
      constructor <;> omega
    · change (headSpans u v w ++ R).length ≤ _
      simp only [List.length_append]; omega
    · simpa only [mass71,List.map_append,List.sum_append] using (show mass71 F + mass71 R=matchCount cs by rw [hmatch,←hRm]; exact congrArg (· + mass71 R) hFm)
termination_by cs.length
private inductive Layout71 : ℕ → List Interval71 → ℕ → Prop where
  | nil (u) : Layout71 u [] u
  | cons {u b m : ℕ} {I : List Interval71} (hu : u<b) (tail : Layout71 b I m) :
      Layout71 u ((u,b)::I) m

private theorem layout_order {u m : ℕ} {I : List Interval71} (h : Layout71 u I m) : u ≤ m := by
  induction h with
  | nil => exact le_rfl
  | cons hu _ ih => exact hu.le.trans ih

private theorem nonempty_layout (a : Interval71) (l : List Interval71) (m : ℕ)
    (hp : ∀ x∈a::l,x.1<x.2) (hc : (a::l).IsChain (fun x y => x.2=y.1))
    (hl : ∀ x∈(a::l).getLast?, x.2=m) : Layout71 a.1 (a::l) m := by
  cases a with
  | mk u b =>
    induction l generalizing u b with
    | nil =>
      have he := hl (u,b) (by simp)
      exact .cons (hp _ (by simp)) (he ▸ Layout71.nil b)
    | cons x l ih =>
      obtain ⟨p,q⟩ := x
      obtain ⟨hh,ht⟩ := List.isChain_cons_cons.mp hc
      have he : b=p := hh
      subst p
      exact .cons (hp _ (by simp)) (ih _ _ (by intro a ha; exact hp a (by simp [ha])) ht (by simpa using hl))

private theorem sorted_layout (I : List Interval71) (m : ℕ) (h : IsSortedPartition m I) :
    Layout71 0 I m := by
  obtain ⟨hp,hc,hh,hl,h0⟩ := h
  cases I with
  | nil => rw [h0 rfl]; exact .nil 0
  | cons a l => exact hh a (by simp) ▸ nonempty_layout a l m hp hc hl

private theorem cut_columns (cs : Cols) (n : ℕ) (hn : n≤(firstWord cs).length) :
    ∃ a b : Cols, cs=a++b ∧ (firstWord a).length=n := by
  induction cs generalizing n with
  | nil =>
    have : n=0 := by simpa [firstWord] using hn
    exact ⟨[],[],rfl,this.symm⟩
  | cons c cs ih =>
    cases n with
    | zero => exact ⟨[],c::cs,rfl,rfl⟩
    | succ n =>
      cases c with
      | ins x =>
        obtain ⟨a,b,he,ha⟩ := ih (n+1) hn
        exact ⟨.ins x::a,b,by simp [he],ha⟩
      | del x =>
        obtain ⟨a,b,he,ha⟩ := ih n (by simpa [firstWord,firstLetters] using hn)
        exact ⟨.del x::a,b,by simp [he],by change (x::firstWord a).length=n+1; simp only [List.length_cons,ha]⟩
      | both x y =>
        obtain ⟨a,b,he,ha⟩ := ih n (by simpa [firstWord,firstLetters] using hn)
        exact ⟨.both x y::a,b,by simp [he],by change (x::firstWord a).length=n+1; simp only [List.length_cons,ha]⟩

private abbrev bank71 (I : List Interval71) (L : List Span) :=
  ((L.map Prod.fst).filter fun z => z∈I).length

private theorem bank_mono (I : List Interval71) (x : Interval71) (L : List Span) :
    bank71 I L ≤ bank71 (x::I) L := by
  induction L with
  | nil => rfl
  | cons z L ih =>
    by_cases h : z.1∈I
    · have hh : z.1∈x::I := List.mem_cons_of_mem _ h
      simpa only [bank71,List.map_cons,List.filter_cons,decide_eq_true_eq,h,hh,if_true,List.length_cons,Nat.add_le_add_iff_right] using ih
    · simp only [bank71,List.map_cons,List.filter_cons,decide_eq_true_eq,if_neg h]
      split
      · exact Nat.le_succ_of_le ih
      · exact ih

/-- Sum the run bounds across a contiguous partition, charging each lost whole interval to an edit. -/
private theorem extract_spans {u m : ℕ} {I : List Interval71} (layout : Layout71 u I m)
    (cs : Cols) (v : ℕ) (hsize : u+(firstWord cs).length=m) :
    ∃ L : List Span, (∀ z∈L, Witness cs u v z ∧ ∃ x∈I, Subinterval z.1 x) ∧
      L.Pairwise beforeSpan ∧ L.length ≤ I.length+edits cs ∧ mass71 L=matchCount cs ∧
      I.length ≤ bank71 I L+edits cs := by
  induction layout generalizing cs v with
  | nil u =>
    have hlen : (firstWord cs).length=0 := by omega
    have hmc := (column_bounds cs).1
    exact ⟨[],by simp,by simp,by simp,by change 0=matchCount cs; omega,by simp⟩
  | @cons u b m I hu tail ih =>
    have hm := layout_order tail
    obtain ⟨p,r,he,hp⟩ := cut_columns cs (b-u) (by omega)
    have hpos : u+(firstWord p).length=b := by omega
    have hrest : b+(firstWord r).length=m := by
      rw [he,left_app,List.length_append] at hsize
      omega
    let V := v+(secondWord p).length
    obtain ⟨F,hF,hFo,hFl,hFm,hW⟩ := runs p u v
    obtain ⟨R,hR,hRo,hRl,hRm,hRb⟩ := ih r V hrest
    have hs : edits cs=edits p+edits r := by rw [he,score_snoc]
    refine ⟨F++R,?_,List.pairwise_append.mpr ⟨hFo,hRo,?_⟩,?_,?_,?_⟩
    · intro z hz
      rcases List.mem_append.mp hz with H|H
      · have w := hF z H
        have K := extend_witness [] p r u v z (by simpa [firstWord,secondWord] using w)
        obtain ⟨h1,_,_,_,h2,_⟩ := witness_bounds w
        exact ⟨by simpa only [List.nil_append,←he] using K, (u,b),by simp,h1,by simpa only [hpos] using h2⟩
      · obtain ⟨w,x,hx,hsub⟩ := hR z H
        have K := extend_witness p r [] u v z (by simpa only [hpos] using w)
        exact ⟨by simpa only [List.append_nil,←he] using K,x,by simp [hx],hsub⟩
    · intro x hx y hy
      obtain ⟨_,_,_,_,h1,h2⟩ := witness_bounds (hF x hx)
      obtain ⟨h3,h4,_⟩ := witness_bounds (hR y hy).1
      exact ⟨h1.trans (hpos ▸ h3),h2.trans h4⟩
    · simp only [List.length_append,List.length_cons]; omega
    · rw [he,match_snoc,←hFm,←hRm]; simp [mass71]
    · have hbank : bank71 ((u,b)::I) (F++R) = bank71 ((u,b)::I) F + bank71 ((u,b)::I) R := by simp [bank71]
      have hRmono := bank_mono I (u,b) R
      have hhead : 1 ≤ bank71 ((u,b)::I) F + edits p := by
        by_cases e : edits p=0
        · obtain ⟨z,hz,hz1⟩ := hW e (by omega)
          have hmem : (u,b) ∈ (F.map Prod.fst).filter (fun x => decide (x∈(u,b)::I)) := by
            apply List.mem_filter.mpr
            exact ⟨List.mem_map.mpr ⟨z,hz,hpos ▸ hz1⟩,by simp⟩
          have hp' := List.length_pos_of_mem hmem
          change 1 ≤ ((F.map Prod.fst).filter fun x => x∈(u,b)::I).length + edits p
          omega
        · omega
      rw [hbank]; simp only [List.length_cons]; omega
private theorem middle_frag (p w r : List ℕ) :
    frag (p++w++r) p.length (p.length+w.length)=w := by
  simp [frag,List.append_assoc]

private theorem prefix_frag (a b : List ℕ) : frag (a++b) 0 a.length=a := by simp [frag]
private theorem suffix_frag (a b : List ℕ) : frag (a++b) a.length (a++b).length=b := by simp [frag]

private theorem witness_words {cs : Cols} {z : Span} (hz : Witness cs 0 0 z) :
    frag (secondWord cs) z.2.1 z.2.2 = frag (firstWord cs) z.1.1 z.1.2 := by
  obtain ⟨p,w,r,_,rfl,rfl⟩ := hz
  simp only [spanAt,Nat.zero_add,left_app,right_app,(same_info w).1,(same_info w).2.1,middle_frag]

private theorem witness_cut {cs : Cols} {z : Span} (hz : Witness cs 0 0 z)
    (hmin : edits cs=ed (firstWord cs) (secondWord cs)) (q : ℕ) (hq : q < ilen z.1) :
    ed (frag (firstWord cs) 0 (z.1.2-q)) (frag (secondWord cs) 0 (z.2.2-q)) +
      ed (frag (firstWord cs) (z.1.2-q) (firstWord cs).length)
        (frag (secondWord cs) (z.2.2-q) (secondWord cs).length) = edits cs := by
  obtain ⟨p,w,r,_,hcs,rfl⟩ := hz
  let n := w.length-q
  let a := p++(w.take n).map sameLetter
  let b := (w.drop n).map sameLetter++r
  have he : cs=a++b := by
    rw [hcs]
    have H : (w.take n).map sameLetter ++ (w.drop n).map sameLetter = w.map sameLetter := by
      rw [←List.map_append,List.take_append_drop]
    simp only [a,b,List.append_assoc]
    rw [←List.append_assoc ((w.take n).map sameLetter) ((w.drop n).map sameLetter) r,H]
  have hwq : q < w.length := by simpa [ilen,spanAt] using hq
  have hn : n ≤ w.length := Nat.sub_le .. 
  have hpn : (0+(firstWord p).length+w.length)-q=(firstWord a).length := by
    simp only [a,left_app,(same_info (w.take n)).1,List.length_append,List.length_take,Nat.min_eq_left hn,Nat.zero_add]
    dsimp [n]; omega
  have hxn : (0+(secondWord p).length+w.length)-q=(secondWord a).length := by
    simp only [a,right_app,(same_info (w.take n)).2.1,List.length_append,List.length_take,Nat.min_eq_left hn,Nat.zero_add]
    dsimp [n]; omega
  change ed (frag (firstWord cs) 0 ((0+(firstWord p).length+w.length)-q))
      (frag (secondWord cs) 0 ((0+(secondWord p).length+w.length)-q)) +
    ed (frag (firstWord cs) ((0+(firstWord p).length+w.length)-q) (firstWord cs).length)
      (frag (secondWord cs) ((0+(secondWord p).length+w.length)-q) (secondWord cs).length) = edits cs
  rw [hpn,hxn,he,left_app,right_app,prefix_frag,prefix_frag,suffix_frag,suffix_frag]
  exact split_optimal a b (he ▸ hmin)
theorem solution (P X : List ℕ) (I : List (ℕ × ℕ)) (k : ℕ)
    (hI : IsSortedPartition P.length I) (hk : k = ed P X) (hkt : k < I.length) :
    ∃ J J' : List (ℕ × ℕ), J.length = J'.length ∧ IsSortedDisjoint J ∧ IsSortedDisjoint J' ∧
      (∀ x ∈ J', x.2 ≤ X.length) ∧
      (J.length ≤ I.length + k ∧ max P.length X.length ≤ (J.map ilen).sum + k ∧
        ∀ x ∈ J, ∃ y ∈ I, Subinterval x y) ∧
      (∀ (j : ℕ) (hj : j < J.length) (hj' : j < J'.length),
        frag X J'[j].1 J'[j].2 = frag P J[j].1 J[j].2) ∧
      (I.length ≤ J.length + k ∧ I.length ≤ (J.filter fun x => x ∈ I).length + k) ∧
      ∀ (j : ℕ) (hj : j < J.length) (hj' : j < J'.length) (q : ℕ), q < ilen J[j] →
        ed (frag P 0 (J[j].2 - q)) (frag X 0 (J'[j].2 - q)) +
          ed (frag P (J[j].2 - q) P.length) (frag X (J'[j].2 - q) X.length) = k := by
  -- The construction works for every edit distance.
  clear hkt
  obtain ⟨cs,hp,hx,hmin⟩ := optimal_cols P X
  subst P
  subst X
  have he : edits cs=k := hmin.trans hk.symm
  obtain ⟨L,hL,horder,hlen,hmass,hbank⟩ :=
    extract_spans (sorted_layout I (firstWord cs).length hI) cs 0 (Nat.zero_add _)
  let J := L.map Prod.fst
  let K := L.map Prod.snd
  have hmem (j : ℕ) (hj : j<L.length) := hL L[j] (List.getElem_mem ..)
  have ho1 : J.Pairwise (fun a b => a.2 ≤ b.1) := List.pairwise_map.mpr (horder.imp fun h => h.1)
  have ho2 : K.Pairwise (fun a b => a.2 ≤ b.1) := List.pairwise_map.mpr (horder.imp fun h => h.2)
  have H := column_bounds cs
  refine ⟨J,K,by simp [J,K],⟨?_,ho1.isChain⟩,⟨?_,ho2.isChain⟩,?_,⟨?_,?_,?_⟩,?_,⟨?_,?_⟩,?_⟩
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
    exact (witness_bounds (hL z hz).1).2.2.1
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
    exact (witness_bounds (hL z hz).1).2.2.2.1
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
    simpa only [Nat.zero_add] using (witness_bounds (hL z hz).1).2.2.2.2.2
  · simpa only [J,List.length_map,he] using hlen
  · have hh : (J.map ilen).sum=matchCount cs := by simpa [J,mass71,Function.comp_def] using hmass
    rw [hh,←he]
    exact max_le H.2.1 H.2.2
  · intro x hx
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hx
    exact (hL z hz).2
  · intro j hj hj'
    simpa only [J,K,List.getElem_map] using witness_words (hmem j (by simpa [J] using hj)).1
  · have hh : bank71 I L ≤ J.length := List.length_filter_le ..
    omega
  · simpa only [J,he,bank71] using hbank
  · intro j hj hj' q hq
    have Hq : q < ilen (L[j]'(by simpa [J] using hj)).1 := by simpa only [J,List.getElem_map] using hq
    simpa only [J,K,List.getElem_map,←he] using witness_cut (hmem j (by simpa [J] using hj)).1 hmin q Hq
