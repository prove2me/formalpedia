-- Prove2me | solution 1 for DynApproxIdx.Main.native_store_errata_symbol_tag
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T17:48:47.981255+00:00
-- url     : https://prove2.me/submissions/64428551-5ec3-4cef-8d10-c077e59903d7

import Definitions.hex_6b.hex_58.Def_DynApproxIdx_Main_NativeErrataSymbolTagStep
import Theorems.hex_d0.hex_57.Thm_DynApproxIdx_Main_native_errata_next_symbol_tag

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataSymbolTagStep DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativeLexCatalogOrder (Key)
open DynApproxIdx.Main.NativeCatalogSliceWindow (data)
open DynApproxIdx.Main.NativeAnchorKeyCompare (Source)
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

private theorem storeValue {R addr arg s index value} (a : val R s addr index) (b : val R s arg value)
    (low : 128 ≤ index) : BEval R (.store addr arg) s 1 (s.put index value) := by
  rw [←a.1,←b.1]
  exact .store a.2 (Or.inr (a.1 ▸ low)) b.2


private theorem addVal {R s e f a b} (u : val R s e a) (v : val R s f b) : val R s (e+f) (a+b) := by
  refine ⟨?_,u.2,v.2⟩
  change e.eval s.mem+f.eval s.mem=_
  rw [u.1,v.1]

private theorem loadVal {R s e p x} (address : val R s e p) (lo : 128 ≤ p) (word : s.mem p=x) (fit : x < R) :
    val R s (Expr.load e) x := by
  refine ⟨(congrArg s.mem address.1).trans word,address.2,?_,?_⟩
  · rw [address.1]
    exact Or.inr lo
  · rw [address.1,word]
    exact fit

private theorem literal {R k : ℕ} (s : NatState) (p : k < R) : val R s (Expr.lit k) k := ⟨rfl,p⟩

private theorem configure {back R q ordered table tmp dest i id depth ht key s}
    (ready : Input back R q ordered table tmp dest i id depth ht key s) :
    ∃ u,BEval R setup s 6 u ∧ u.mem 0=key.vector ∧ u.mem 1=key.slices.length ∧ u.mem 2=depth ∧
      u.mem 3=depth+1 ∧ u.mem 4=tmp ∧ u.input=s.input ∧ u.output=s.output ∧
      ∀j,5 ≤ j → j≠15 → u.mem j=s.mem j := by
  obtain ⟨ordLo,tableLo,tmpLo,_,headerLo,vecLo⟩:=ready.memoryLow
  obtain ⟨o,t,l,w,oDest,idx⟩:=ready.regs
  obtain ⟨ordHi,tableHi,descHi⟩:=ready.pointerFit
  have stop:=ready.depthFit
  have bound:=ready.tailFit.1
  obtain ⟨vecHi,roof,_⟩:=ready.separate
  let a:=s.put 15 key.descriptor
  let b:=a.put 0 key.vector
  let c:=b.put 1 key.slices.length
  let d:=c.put 2 depth
  let e:=d.put 3 (depth+1)
  let u:=e.put 4 tmp
  have ord:=addVal (regVal (R:=R) s 8 ordered (by decide) o (by omega)) (regVal s 14 i (by decide) idx (by omega))
  have rawId:=loadVal ord (by omega) ready.orderedAt (by omega)
  have recordAddress := addVal (regVal s 10 table (by decide) t (by omega)) rawId
  have first : BEval R (.set 15 sourceRow) s 1 a :=
    putValue (loadVal recordAddress (by omega) ready.entryAt (by omega))
  have word0 : a.mem (key.descriptor+0)=key.vector := by
    simpa [a,Key.words,NatState.put,Function.update_of_ne (by omega : key.descriptor≠15)] using ready.keyAt 0 (by change 0 < 3;decide)
  have get0 : val R a (descriptorValue 0) key.vector := by
    apply loadVal (addVal (regVal a 15 key.descriptor (by decide) (by simp [a,NatState.put]) (by omega))
      (literal a (by omega : 0 < R))) (by omega) word0 (by omega)
  have second : BEval R (.set 0 (descriptorValue 0)) a 1 b := putValue get0
  have word1 : b.mem (key.descriptor+1)=key.slices.length := by
    simpa [a,b,Key.words,NatState.put,Function.update_of_ne (by omega : key.descriptor+1≠15),
      Function.update_of_ne (by omega : key.descriptor+1≠0)] using ready.keyAt 1 (by change 1 < 3;decide)
  have get1 : val R b (descriptorValue 1) key.slices.length := by
    apply loadVal (addVal (regVal b 15 key.descriptor (by decide) (by simp [a,b,NatState.put]) (by omega))
      (literal b (by omega : 1 < R))) (by omega) word1 (by omega)
  have third : BEval R (.set 1 (descriptorValue 1)) b 1 c := putValue get1
  have fourth : BEval R (.set 2 (reg 11)) c 1 d :=
    putValue (regVal c 11 depth (by decide) l (by omega))
  have fifth : BEval R (.set 3 (reg 11+1)) d 1 e :=
    putValue (addVal (regVal d 11 depth (by decide) l (by omega)) (literal d (by omega : 1 < R)))
  have sixth : BEval R (.set 4 (reg 12)) e 1 u := putValue (regVal e 12 tmp (by decide) w (by omega))
  refine ⟨u,.seq first (.seq second (.seq third (.seq fourth (.seq fifth (.seq sixth (.skip _)))))),
    by simp [u,e,d,c,b,NatState.put],by simp [u,e,d,c,NatState.put],by simp [u,e,d,NatState.put],
    by simp [u,e,NatState.put],by simp [u,NatState.put],rfl,rfl,?_⟩
  intro j low no
  simp [u,e,d,c,b,a,NatState.put,Function.update_of_ne no,Function.update_of_ne (by omega : j≠0),
    Function.update_of_ne (by omega : j≠1),Function.update_of_ne (by omega : j≠2),
    Function.update_of_ne (by omega : j≠3),Function.update_of_ne (by omega : j≠4)]

private theorem tagFit (back : Bool) (R depth : ℕ) (key : Key) (pos : 0 < R)
    (wide : ∀ x∈key.slices,∀a∈x.doc.word,a+1 < R) : tag back depth key < R := by
  let rest:=(key.text back).drop depth
  change BatchedErrata.nextKey rest < R
  cases h : rest with
  | nil => exact pos
  | cons a as =>
    have inside : a∈(key.text back).drop depth := by change a∈rest;rw [h];exact List.mem_cons_self ..
    have row : a∈key.text back := List.mem_of_mem_drop inside
    change a∈key.slices.flatMap (NativeCatalogSlice.view back) at row
    obtain ⟨x,mem,aAt⟩:=List.mem_flatMap.mp row
    have seek := List.mem_of_mem_take aAt
    have raw : a∈x.doc.word := by
      cases back
      · exact List.mem_of_mem_drop seek
      · exact List.mem_of_mem_take (List.mem_reverse.mp seek)
    exact wide x mem a raw

theorem solution : NativeErrataSymbolTagStep.Spec := by
  constructor
  · intro back R q ordered table tmp dest i id depth height key s ready
    obtain ⟨ordLo,tableLo,tmpLo,destLo,headLo,vecLo⟩:=ready.memoryLow
    obtain ⟨tmpHi,destHi⟩:=ready.tailFit
    obtain ⟨below,roof,tmpApart⟩:=ready.separate
    obtain ⟨_,_,_,_,dr,ir⟩:=ready.regs
    obtain ⟨u,prep,u0,u1,u2,u3,u4,ip,ot,preserve⟩:=configure ready
    have sourceU : wordsAt u.mem key.vector (data key.slices) := by
      intro j within
      exact (preserve _ (by omega) (by omega)).trans (ready.dataAt j within)
    have model : NativeErrataSymbolTag.Input back R q key.vector tmp depth height key.slices u := by
      refine ⟨⟨vecLo,by omega,tmpLo,tmpHi,Or.inl (below.trans roof),⟨by omega,ready.depthFit⟩,
        ready.extentFit,sourceU,ready.fields,u0,u1,u2,u3,u4⟩,roof,?_⟩
      intro x mem
      obtain ⟨doc,ht,letters⟩:=ready.documents x mem
      exact ⟨keepSource x.doc doc (fun j lo _=>preserve j (by omega) (by omega)),ht,letters⟩
    obtain ⟨n,v,nb,read,encoded,vi,vo,frame⟩:=native_errata_next_symbol_tag.1
      back R q key.vector tmp depth height key.slices u model
    have r13 : v.mem 13=dest := (frame 13 (by decide) (Or.inl (by omega))).trans ((preserve 13 (by decide) (by decide)).trans dr)
    have r14 : v.mem 14=i := (frame 14 (by decide) (Or.inl (by omega))).trans ((preserve 14 (by decide) (by decide)).trans ir)
    let z:=tag back depth key
    let d:=v.put (dest+i) z
    have outputValue : val R v (reg 46) z :=
      regVal v 46 z (by decide) encoded (tagFit back R depth key (by omega) (fun x mem=>(ready.documents x mem).2.2))
    have address := addVal (regVal (R:=R) v 13 dest (by decide) r13 (by omega)) (regVal v 14 i (by decide) r14 (by omega))
    have last : BEval R publish v 1 d := storeValue address outputValue (by omega)
    refine ⟨6+(n+1),d,by omega,.seq prep (.seq read last),by simp [d,z,NatState.put],
      vi.trans ip,vo.trans ot,?_⟩
    intro j no off scope
    have away : 5 ≤ j ∧ j≠15 := by
      constructor
      · by_contra h
        interval_cases j <;> exact no (by decide)
      · rintro rfl
        exact no (by decide)
    have noTag : j∉NativeErrataSymbolTag.scratch := fun h=>no (Finset.mem_union.mpr (Or.inr h))
    exact (by simp [d,NatState.put,Function.update_of_ne off] : d.mem j=v.mem j).trans
      ((frame j noTag scope).trans (preserve j away.1 away.2))
  · intro back
    have prep : setup.room := by dsimp [setup,sourceRow,descriptorValue,cmds,Cmd.room,Expr.need];decide
    have pub : publish.room := by dsimp [publish,Cmd.room,Expr.need];decide
    exact ⟨prep,native_errata_next_symbol_tag.2 back,pub⟩
