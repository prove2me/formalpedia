-- Prove2me | solution 1 for DynApproxIdx.Main.native_clip_catalog_slice_descriptor
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T17:34:27.046396+00:00
-- url     : https://prove2.me/submissions/f64997f8-d156-4664-b829-1d82abb2beaa

import Definitions.hex_76.hex_d2.Def_DynApproxIdx_Main_NativeCatalogSliceClip

open DynApproxIdx.Main DynApproxIdx.Main.NativeCatalogSliceClip DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativeCatalogSlice
open DynApproxIdx.Main.NativeAnchorKeyCompare (endpoint oriented)
open DynApproxIdx.Main.SignatureArena (emitFields pointer)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private theorem suffixView (back : Bool) (x : Slice) (l : ℕ)
    (valid : endpoint back x.doc.word.length x.start x.size) (le : l ≤ x.size) :
    (oriented back x.doc.word (position back x.start l)).take (x.size-l)=(view back x).drop l ∧
    endpoint back x.doc.word.length (position back x.start l) (x.size-l) := by
  cases back
  · simp only [position,oriented,NativeCatalogSlice.view,endpoint,Bool.false_eq_true,if_false] at *
    rw [List.drop_take,List.drop_drop]
    exact ⟨rfl,by omega⟩
  · simp only [position,oriented,NativeCatalogSlice.view,endpoint,if_true] at *
    rw [List.drop_take,List.drop_reverse,List.length_take,Nat.min_eq_left valid.2,List.take_take,Nat.min_eq_left (Nat.sub_le ..)]
    exact ⟨rfl,by omega,by omega⟩

private theorem semantics (back : Bool) (x : Slice) (l r : ℕ) (lr : l ≤ r) (rx : r ≤ x.size)
    (valid : endpoint back x.doc.word.length x.start x.size) :
    let y:=clip back x l r
    view back y=((view back x).drop l).take (r-l) ∧ endpoint back y.doc.word.length y.start y.size := by
  obtain ⟨same,good⟩:=suffixView back x l valid (lr.trans rx)
  refine ⟨?_,?_⟩
  · change (oriented back x.doc.word (position back x.start l)).take (r-l)=((NativeCatalogSlice.view back x).drop l).take (r-l)
    rw [←same,List.take_take,Nat.min_eq_left (by omega : r-l ≤ x.size-l)]
  · cases back <;> simp only [clip,endpoint,if_true,if_false,Bool.false_eq_true] at good ⊢ <;> omega

private def val (R : ℕ) (s : NatState) (e : Expr) (x : ℕ) : Prop :=
  e.eval s.mem=x ∧ e.small R s.mem
private theorem regVal {R} (s : NatState) (r v : ℕ) (small : r < 64) (eq : s.mem r=v) (fit : v < R) :
    val R s (reg r) v := ⟨eq,Or.inl small,eq ▸ fit⟩

private theorem fieldValue {R src dst l r : ℕ} {x : Slice} {s : NatState} (ok : Input R src dst l r x s)
    (j : ℕ) (bound : j < 6) :
    val R s (atWord 26 j) (words x)[j]! := by
  have fit:=ok.srcHi
  have adr : (reg 26+.lit j:Expr).eval s.mem=src+j := by change s.mem 26+j=src+j;rw [ok.source]
  have present := ok.inRow j (by simpa [words] using bound)
  have vf : (words x)[j]! < R := by
    have inside : j < (words x).length := by simpa [words] using bound
    rw [getElem!_pos (words x) j inside]
    exact ok.bounded _ (List.getElem_mem inside)
  refine ⟨?_,⟨(regVal s 26 src (by decide) ok.source (by omega)).2,by change j<R;omega⟩,?_,?_⟩
  · change s.mem ((reg 26+.lit j:Expr).eval s.mem)=(words x)[j]!
    rw [adr]
    exact present
  · rw [adr]
    exact Or.inr (by have := ok.srcLo;omega)
  · rw [adr,present]
    exact vf

private abbrev Plan := List (Expr×ℕ)

private def plan (back : Bool) (x : Slice) (l r : ℕ) : Plan :=
  [(atWord 26 0,x.directory),(atWord 26 1,x.tag),(atWord 26 2,x.doc.root),(atWord 26 3,x.doc.inverseBase),
    (coord back (atWord 26 4) (reg 28),position back x.start l),(reg 29-reg 28,r-l)]

private theorem inspectPlan {R src dst l r : ℕ} {x : Slice} {s : NatState} (back : Bool)
    (lr : l≤r) (rx : r≤x.size) (input : Input R src dst l r x s) :
    ∀ cell ∈ plan back x l r,val R s cell.1 cell.2 := by
  intro cell mem
  have limit : x.size<R := input.bounded _ (by simp [words])
  have vl:=regVal (R:=R) s 28 l (by decide) input.lower (by omega)
  have vr:=regVal (R:=R) s 29 r (by decide) input.upper (by omega)
  simp [plan] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · simpa [words] using fieldValue input 0 (by decide)
  · simpa [words] using fieldValue input 1 (by decide)
  · simpa [words] using fieldValue input 2 (by decide)
  · simpa [words] using fieldValue input 3 (by decide)
  · have st : val R s (atWord 26 4) x.start := by simpa [words] using fieldValue input 4 (by decide)
    cases back <;> simp only [coord,position,if_true,if_false,Bool.false_eq_true]
    · refine ⟨?_,st.2,vl.2⟩
      change (atWord 26 4).eval s.mem+s.mem 28=x.start+l
      rw [st.1,input.lower]
    · refine ⟨?_,st.2,vl.2⟩
      change (atWord 26 4).eval s.mem-s.mem 28=x.start-l
      rw [st.1,input.lower]
  · refine ⟨?_,vr.2,vl.2⟩
    change s.mem 29-s.mem 28=r-l
    rw [input.upper,input.lower]

private theorem transfer {R src dst l r : ℕ} {x : Slice} {s d : NatState}
    (input : Input R src dst l r x s) (f : ∀j,(j < dst ∨ dst+6 ≤ j) → d.mem j=s.mem j) :
    Input R src dst l r x d := by
  have low:=input.dstLo
  refine ⟨input.srcLo,input.srcHi,low,input.dstHi,input.apart,?_,input.bounded,
    (f 26 (Or.inl (by omega))).trans input.source,(f 27 (Or.inl (by omega))).trans input.destination,
    (f 28 (Or.inl (by omega))).trans input.lower,(f 29 (Or.inl (by omega))).trans input.upper⟩
  intro j hj
  have h : j < 6 := by simpa [words] using hj
  have sep := input.apart
  exact (f (src+j) (by omega)).trans (input.inRow j hj)

private theorem storePlan {R src dst l r : ℕ} {x : Slice} (p : Plan) (j : ℕ) (s : NatState)
    (room : j+p.length ≤ 6) (input : Input R src dst l r x s)
    (checked : ∀ s,Input R src dst l r x s → ∀c∈p,val R s c.1 c.2) :
    ∃ d,BEval R (emitFields 27 j (p.map Prod.fst)) s p.length d ∧ wordsAt d.mem (dst+j) (p.map Prod.snd) ∧
      d.input=s.input ∧ d.output=s.output ∧ ∀k,(k < dst+j ∨ dst+j+p.length ≤ k) → d.mem k=s.mem k := by
  induction p generalizing j s with
  | nil => exact ⟨s,.skip _,by simp [wordsAt],rfl,rfl,fun _ _=>rfl⟩
  | cons cell tail ih =>
    let u:=s.put (dst+j) cell.2
    have low:=input.dstLo
    have high:=input.dstHi
    have hf : j < 6 := by simp at room;omega
    have need : (pointer 27 j).eval s.mem=dst+j := by change s.mem 27+j=dst+j;rw [input.destination]
    have addr : (pointer 27 j).small R s.mem := ⟨(regVal s 27 dst (by decide) input.destination (by omega)).2,by change j<R;omega⟩
    have data := checked s input cell (List.mem_cons_self ..)
    have ext : Outside 64 ((pointer 27 j).eval s.mem) := by rw [need];exact Or.inr (by omega)
    have first : BEval R (.store (pointer 27 j) cell.1) s 1 u := by
      change BEval R _ s 1 (s.put (dst+j) cell.2)
      rw [←need,←data.1]
      exact .store addr ext data.2
    have keep (k : ℕ) (no : k≠dst+j) : u.mem k=s.mem k := Function.update_of_ne no _ _
    have next := transfer input (fun k away=>keep k (by omega))
    obtain ⟨d,more,rest,ip,ot,preserve⟩:=ih (j+1) u (by simp at room;omega) next
      (fun z inv c h=>checked z inv c (List.mem_cons_of_mem _ h))
    refine ⟨d,?_,?_,ip,ot,?_⟩
    · change BEval R (.seq (.store (pointer 27 j) cell.1) (emitFields 27 (j+1) (tail.map Prod.fst))) s (tail.length+1) d
      rw [Nat.add_comm tail.length 1]
      exact .seq first more
    · intro k bound
      cases k with
      | zero =>
        change d.mem (dst+j+0)=_
        rw [Nat.add_zero,(preserve _ (Or.inl (by omega)))]
        simp [u,NatState.put]
      | succ k =>
        have small : k < (tail.map Prod.snd).length := by simp at bound ⊢;omega
        simpa [Nat.add_assoc,Nat.add_comm 1] using rest k small
    · intro k outside
      have ne : k≠dst+j := by simp at outside;omega
      exact (preserve k (by simp at outside;omega)).trans (keep k ne)

theorem solution : NativeCatalogSliceClip.Spec := by
  refine ⟨semantics,?_,?_⟩
  · intro back R src dst l r x s lr rx valid fits input
    let pp:=plan back x l r
    have order : pp.length=6 := rfl
    have code : pp.map Prod.fst=fields back := rfl
    have image : pp.map Prod.snd=words (clip back x l r) := rfl
    obtain ⟨d,run,read,ip,ot,preserve⟩:=storePlan pp 0 s (by rw [order]) input
      (fun v layout=>inspectPlan back lr rx layout)
    have pose := (semantics back x l r lr rx valid).2
    have leftFit : position back x.start l<R := by
      cases back <;> simp only [clip,endpoint,position,if_true,if_false,Bool.false_eq_true] at pose ⊢ <;> omega
    have lenFit : r-l<R := by have := input.bounded x.size (by simp [words]);omega
    have keys (j : ℕ) (h : j∈words (clip back x l r)) : j<R := by
      simp [words,clip] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl
      · exact input.bounded _ (by simp [words])
      · exact input.bounded _ (by simp [words])
      · exact input.bounded _ (by simp [words])
      · exact input.bounded _ (by simp [words])
      · exact leftFit
      · exact lenFit
    rw [order,code] at run
    rw [image,Nat.add_zero] at read
    exact ⟨d,run,read,keys,ip,ot,fun j h=>preserve j (by simpa [order] using h)⟩
  · intro back
    cases back <;> dsimp [program,fields,emitFields,pointer,coord,atWord,Cmd.room,Expr.need] <;> decide
