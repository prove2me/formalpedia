-- Prove2me | solution 1 for DynApproxIdx.Main.native_errata_next_symbol_tag
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T17:46:01.688003+00:00
-- url     : https://prove2.me/submissions/b0ce45b5-1332-4dfa-8668-8db695523142

import Definitions.hex_bb.hex_19.Def_DynApproxIdx_Main_NativeErrataSymbolTag
import Theorems.hex_17.hex_87.Thm_DynApproxIdx_Main_native_read_catalog_slice_head
import Theorems.hex_ce.hex_da.Thm_DynApproxIdx_Main_native_materialize_catalog_slice_window

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataSymbolTag DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativeCatalogSlice (Slice words)
open DynApproxIdx.Main.NativeCatalogSliceWindow (data spell window)
open DynApproxIdx.Main.NativeAnchorKeyCompare (Source endpoint oriented)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)
open DynApproxIdx.Main.SignatureArena (Bin placed)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private def val (R : ℕ) (s : NatState) (e : Expr) (x : ℕ) : Prop :=
  e.eval s.mem=x ∧ e.small R s.mem
private theorem regVal {R} (s : NatState) (r v : ℕ) (small : r < 64) (eq : s.mem r=v) (fit : v < R) :
    val R s (reg r) v := ⟨eq,Or.inl small,eq ▸ fit⟩
private theorem putValue {R r e s v} (h : val R s e v) : BEval R (.set r e) s 1 (s.put r v) := by
  rw [←h.1]
  exact .set h.2

private theorem carryPlaced {B R top : ℕ} {m n : ℕ→ℕ} (t : Bin) (p : ℕ)
    (valid : placed B R top m p t) (keep : ∀j,128 ≤ j → j < top → n j=m j) : placed B R top n p t := by
  induction t generalizing p with
  | tip k id =>
    rcases valid with ⟨lo,hi,values,ok⟩
    refine ⟨lo,hi,?_,ok⟩
    intro i
    rw [keep (p+i) (by omega) (by have := i.isLt;omega),keep (p+5) (by omega) (by omega),keep (p+6) (by omega) (by omega)]
    exact values i
  | fork ar a b ia ib =>
    rcases valid with ⟨lo,hi,values,x,y⟩
    have la:=keep (p+5) (by omega) (by omega)
    have lb:=keep (p+6) (by omega) (by omega)
    refine ⟨lo,hi,?_,?_⟩
    · intro i
      rw [keep (p+i) (by omega) (by have := i.isLt;omega),la,lb]
      exact values i
    · exact ⟨la ▸ ia _ x,lb ▸ ib _ y⟩

private theorem keepSource {R q : ℕ} (x : NativeAnchorKeyCompare.Document) {s d : NatState}
    (old : Source R q x s.mem) (keep : ∀j,128 ≤ j → j < q → d.mem j=s.mem j) : Source R q x d.mem := by
  obtain ⟨rootFit,invLo,invHi,topBound,len,letters,inv,t⟩:=old
  refine ⟨rootFit,invLo,invHi,topBound,len,letters,?_,?_⟩
  · intro j a occurs
    have size : j < x.names.length := (List.getElem?_eq_some_iff.mp occurs).choose
    exact (keep _ (by omega) (by omega)).trans (inv j a occurs)
  · intro nonempty
    obtain ⟨tree,h,sp,place⟩:=t nonempty
    exact ⟨tree,h,sp,carryPlaced tree x.root place (fun j lo hi=>keep j lo (by omega))⟩

private theorem origin (back : Bool) (xs : List Slice) (l r : ℕ) (y : Slice)
    (mem : y∈window back xs l r) :
    0 < y.size ∧ ∃ x∈xs,y.doc=x.doc := by
  induction xs generalizing l r with
  | nil => simp [window] at mem
  | cons x xs ih =>
    rw [window] at mem
    split at mem
    · rename_i hit
      rcases List.mem_cons.mp mem with rfl | inTail
      · exact ⟨by change 0 < min x.size r-min x.size l;omega,x,List.mem_cons_self ..,rfl⟩
      · obtain ⟨p,z,m,eq⟩:=ih _ _ inTail
        exact ⟨p,z,List.mem_cons_of_mem _ m,eq⟩
    · obtain ⟨p,z,m,eq⟩:=ih _ _ mem
      exact ⟨p,z,List.mem_cons_of_mem _ m,eq⟩

private theorem spellHead (back : Bool) (y : Slice) (ys : List Slice) (positive : 0 < y.size)
    (ok : endpoint back y.doc.word.length y.start y.size) :
    (spell back (y::ys)).head?=(NativeCatalogSlice.view back y).head? := by
  have lengthEq : (NativeCatalogSlice.view back y).length=y.size := by
    cases back <;> simp only [NativeCatalogSlice.view,oriented,endpoint,if_true,if_false,Bool.false_eq_true,List.length_take,
      List.length_reverse,List.length_drop] at * <;> omega
  have head : (NativeCatalogSlice.view back y).head?.isSome := by
    cases h : (NativeCatalogSlice.view back y).head? with
    | none =>
      have nil := List.head?_eq_none_iff.mp h
      rw [nil,List.length_nil] at lengthEq
      omega
    | some a => rfl
  change (NativeCatalogSlice.view back y++spell back ys).head?=_
  rw [List.head?_append]
  cases h : (NativeCatalogSlice.view back y).head? <;> simp_all

private theorem tagByHead (xs : List ℕ) :
    BatchedErrata.nextKey xs = (xs.head?.map (·+1)).getD 0 := by
  cases xs <;> rfl

private theorem atFirst (m : ℕ→ℕ) (p : ℕ) (y : Slice) (ys : List Slice)
    (row : wordsAt m p (data (y::ys))) : NativeCatalogSlice.atSlice m p y := by
  intro j hj
  change j < (words y).length at hj
  have bound : j < (words y++data ys).length := by simp;omega
  have h := row j bound
  change m (p+j)=(words y++data ys)[j]! at h
  rw [getElem!_pos (words y++data ys) j bound,List.getElem_append_left hj] at h
  exact h

theorem solution : NativeErrataSymbolTag.Spec := by
  constructor
  · intro back R q src tmp depth ht xs s ready
    let out:=window back xs depth (depth+1)
    have tlo:=ready.clip.dstLo
    have thi:=ready.clip.dstHi
    have roof:=ready.documentsBelow
    obtain ⟨i,u,ib,clipped,stored,count,ip,ot,preserve⟩:=native_materialize_catalog_slice_window.2.1
      back R src tmp depth (depth+1) xs s ready.clip
    have semantic:=native_materialize_catalog_slice_window.1 back xs depth (depth+1) (by omega)
      (fun x mem=>(ready.clip.fields x mem).1)
    have bound : out.length ≤ xs.length := semantic.2.1
    have head : (spell back out).head?=((spell back xs).drop depth).head? := by
      have spelled : spell back out=((spell back xs).drop depth).take 1 := by
        simpa [show depth+1-depth=1 by omega] using semantic.1
      rw [spelled,List.head?_eq_getElem?,List.head?_eq_getElem?,List.getElem?_take_of_lt (by decide : 0 < 1)]
    rw [tagByHead,←head]
    have countOk : val R u (reg 7) out.length := regVal u 7 out.length (by decide) count (by omega)
    have zero : val R u 0 0 := ⟨rfl,by change 0 < R;omega⟩
    have keepDocs (j : ℕ) (jLo : 128 ≤ j) (jHi : j < q) : u.mem j=s.mem j := by
      apply preserve j _ (Or.inl (by omega))
      simp [NativeCatalogSliceWindow.scratch]
      omega
    have joined (j : ℕ) (jNo : j∉scratch) (rg : j < tmp ∨ tmp+6*xs.length ≤ j) : u.mem j=s.mem j :=
      preserve j (fun h=>jNo (Finset.mem_union.mpr (Or.inl h))) rg
    cases state : out with
    | nil =>
      let d:=u.put 46 0
      have none : out.length=0 := by rw [state];rfl
      have stop : BEval R (finish back) u 2 d := .no ⟨zero.2,countOk.2⟩
        (by rw [zero.1,countOk.1,none]) (putValue zero)
      refine ⟨i+2,d,by omega,.seq clipped stop,by simp [d,NatState.put,spell],ip,ot,?_⟩
      intro j no rg
      have neq : j≠46 := by rintro rfl;exact no (by decide)
      exact (by simp [d,NatState.put,Function.update_of_ne neq] : d.mem j=u.mem j).trans (joined j no rg)
    | cons y ys =>
      have selected : y∈out := by rw [state];exact List.mem_cons_self ..
      obtain ⟨positive,x,mem,docEq⟩:=origin back xs depth (depth+1) y selected
      obtain ⟨source,height,letters⟩:=ready.documents x mem
      rw [←docEq] at source height letters
      have sourceU:=keepSource y.doc source keepDocs
      have outFit : tmp+6 < R := by rw [state,List.length_cons] at bound;omega
      have s4:=ready.clip.registers.2.2.2.2
      have u4 : u.mem 4=tmp := (preserve 4 (by decide) (Or.inl (by omega))).trans s4
      let v:=u.put 26 tmp
      have copy : BEval R (.set 26 (reg 4)) u 1 v := putValue (regVal u 4 tmp (by decide) u4 (by omega))
      have keepV (j : ℕ) (no : j≠26) : v.mem j=u.mem j := by simp [v,NatState.put,Function.update_of_ne no]
      have documentV := keepSource y.doc sourceU (fun j lo _=>keepV j (by omega))
      have rows : wordsAt u.mem tmp (data (y::ys)) := by
        change wordsAt u.mem tmp (data out) at stored
        rwa [state] at stored
      have sliceV : NativeCatalogSlice.atSlice v.mem tmp y := by
        intro j hj
        exact (keepV _ (by omega)).trans (atFirst u.mem tmp y ys rows j hj)
      have model : NativeCatalogSliceHead.Input back R q tmp y v :=
        ⟨tlo,outFit,by omega,sliceV,by simp [v,NatState.put],positive,semantic.2.2 y selected,documentV⟩
      obtain ⟨j,a,w,jb,read,letter,raw,wi,wo,frame⟩:=native_read_catalog_slice_head.1 back R q tmp y v model
      have rawMem : a ∈ y.doc.word := by
        have good := List.mem_of_getElem? (List.head?_eq_getElem?.symm.trans letter)
        have viewMem : a∈NativeCatalogSlice.view back y := good
        have inOriented := List.mem_of_mem_take viewMem
        cases back
        · exact List.mem_of_mem_drop inOriented
        · have taken : a∈(y.doc.word.take y.start) := List.mem_reverse.mp inOriented
          exact List.mem_of_mem_take taken
      have letterSize:=letters a rawMem
      let d:=w.put 46 (a+1)
      have raised : val R w (reg 46+1) (a+1) := by
        refine ⟨?_,(regVal w 46 a (by decide) raw (by omega)).2,by change 1 < R;omega⟩
        change w.mem 46+1=a+1
        rw [raw]
      have tail : BEval R (incr 46) w 1 d := putValue raised
      have existsHead : 0 < out.length := by rw [state];simp
      have test : BEval R (finish back) u (1+(1+(j+1))) d :=
        .yes ⟨zero.2,countOk.2⟩ (by rw [zero.1,countOk.1];exact existsHead) (.seq copy (.seq read tail))
      have ans : (spell back out).head?=some a := by
        rw [state,spellHead back y ys positive (semantic.2.2 y selected)]
        exact letter
      rw [state] at ans
      refine ⟨i+(1+(1+(j+1))),d,by omega,.seq clipped test,by simp [d,NatState.put,ans],wi.trans ip,wo.trans ot,?_⟩
      intro k no scope
      have no26 : k≠26 := by rintro rfl;exact no (by decide)
      have no46 : k≠46 := by rintro rfl;exact no (by decide)
      have outHead : k∉NativeCatalogSliceHead.scratch := fun h=>no (Finset.mem_union.mpr (Or.inr h))
      exact (by simp [d,NatState.put,Function.update_of_ne no46] : d.mem k=w.mem k).trans
        ((frame k outHead).trans ((keepV k no26).trans (joined k no scope)))
  · intro back
    have endRoom : (finish back).room := by
      exact ⟨⟨by decide,by decide⟩,
        ⟨by dsimp [Cmd.room,Expr.need];decide,native_read_catalog_slice_head.2 back,by dsimp [incr,Cmd.room,Expr.need];decide⟩,
        by dsimp [Cmd.room,Expr.need];decide⟩
    exact ⟨native_materialize_catalog_slice_window.2.2 back,endRoom⟩
