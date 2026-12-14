-- Prove2me | solution 1 for DynApproxIdx.Main.native_measured_query_publication
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-14T14:44:41.973278+00:00
-- url     : https://prove2.me/submissions/182bb723-57f3-40ae-b93f-16f5ce8fdbd0

import Definitions.hex_d6.hex_74.Def_DynApproxIdx_Main_NativeMeasuredQueryPublication
import Theorems.hex_46.hex_3c.Thm_DynApproxIdx_Main_native_parse_items_decode
import Theorems.hex_d2.hex_a7.Thm_DynApproxIdx_Main_native_faithful_built_rows
import Theorems.hex_89.hex_0d.Thm_DynApproxIdx_Main_native_faithful_by_entries
import Theorems.hex_94.hex_0e.Thm_DynApproxIdx_Main_measured_sequence_splice

open DynApproxIdx.Main DynApproxIdx.Main.NativeMeasuredQueryPublication
open DynApproxIdx.Main.NativeMeasuredQueryDirectory (QueryRow Retained tree)
open DynApproxIdx.Main.NumericParsePass (target pack put spells Item decode)
open DynApproxIdx.Main.NativeReplacementTree (Row build entry namedRows arity unitWidth)
open DynApproxIdx.Main.NativeFaithfulExtend (vocDec vocName)
open DynApproxIdx.Main.NativeFaithfulEntries (leafOK)
open DynApproxIdx.Main.NativeNumericFormation (Pass)
open DynApproxIdx.Main.MeasuredSequence DynApproxIdx.Main.OrderedNameTable
open DynApproxIdx.Main.NativeRunAndPublishQueryLayer (row turn)
open DynApproxIdx.Main.NativeInternedParsePass (symbols)
open DynApproxIdx.Main.SignatureArena (observe)
open DynApproxIdx.Main.RangeTree.RAM
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
private def lastEntry (xs : List OrderedNameTable.Entry) : Measure := xs.getLast?.map (fun x=>digits x.1)

private theorem listSplice (old replacement : Table) (i n : ℕ) (sound : Sound orderOps old) (rep : Sound orderOps replacement) :
    Sound orderOps (splice orderOps old i n replacement) ∧
    MeasuredSequence.flatten (splice orderOps old i n replacement)=
      (MeasuredSequence.flatten old).take i++MeasuredSequence.flatten replacement++((MeasuredSequence.flatten old).drop i).drop n := by
  apply (measured_sequence_splice _ _ orderOps lastEntry (by intro x;rfl) ?_).1 _ _ _ _ sound rep
  intro xs ys
  simp only [lastEntry,List.getLast?_append,orderOps]
  cases ys.getLast? <;> rfl

private theorem itemWidth (L : List ParseSymbol) (width : ℕ→ℕ)
    (correct : ∀i x,L[i]?=some x → width i=x.spell.length)
    (x : Item) (y : ParseSymbol) (meaning : target L x = some y) (i : ℕ) :
    arity (x,i)*unitWidth width (x,i) = y.spell.length := by
  cases x with
  | keep n => simpa [unitWidth,arity] using correct n y meaning
  | make key =>
    cases key with
    | letter a =>
      simp [target,decode] at meaning
      subst y
      simp [arity,unitWidth,ParseSymbol.spell]
    | power n m =>
      cases h : L[n]? with
      | none => simp [target,decode,h] at meaning
      | some a =>
        simp [target,decode,h] at meaning
        subst y
        simp [arity,unitWidth,ParseSymbol.spell,correct n a h]
    | pair n m =>
      cases h : L[n]? with
      | none => simp [target,decode,h] at meaning
      | some a =>
        cases g : L[m]? with
        | none => simp [target,decode,h,g] at meaning
        | some b =>
          simp [target,decode,h,g] at meaning
          subst y
          simp [arity,unitWidth,ParseSymbol.spell,correct n a h,correct m b g]

private theorem decoded (V : List ParseSymbol) (nd : V.Nodup) (id : ℕ) (s : ParseSymbol)
    (get : V[id]?=some s) : vocDec V id=s ∧ vocName V s=id ∧ s∈V := by
  have eq:=List.getElem?_eq_some_iff.mp get
  refine ⟨by simp [vocDec,get],?_,?_⟩
  · rw [←eq.2]
    exact List.Nodup.idxOf_getElem nd _ eq.1
  · rw [←eq.2]
    exact List.getElem_mem _

private theorem nextMode (mode : Pass) (V : List ParseSymbol) (side : ℕ→Bool) :
    NativeParseInfo.kind (nextPass mode V side)=turn mode ∧
    NativeLiteralSliceEqual.half (nextPass mode V side)=NativeRunAndPublishQueryLayer.half (turn mode) := by
  cases mode <;> exact ⟨rfl,rfl⟩

private theorem leaves (L V : List ParseSymbol) (width : ℕ→ℕ)
    (nd : V.Nodup) (correct : ∀i x,L[i]?=some x → width i=x.spell.length)
    (mode : Pass) (side : ℕ→Bool) (nosample : mode=.pairs → ∀i,side i=false)
    (t : Table) (rs : List Item) (ss : List ParseSymbol)
    (items : List.Forall₂ (fun x y=>target L x=some y) rs ss)
    (names : spells V (pack t rs).1 ss) :
    ∀r∈namedRows t rs,leafOK (nextPass mode V side) (vocDec V) (vocName V) (entry width side r) := by
  induction rs generalizing t ss with
  | nil => simp [namedRows]
  | cons item rest ih =>
    cases items with
    | cons hitem hrest =>
      rename_i y ys
      change List.Forall₂ (fun i a=>V[i]?=some a) ((put t item).1::(pack (put t item).2 rest).1) (y::ys) at names
      cases names with
      | cons hid htail =>
        intro r hr
        simp only [namedRows,List.mem_cons] at hr
        rcases hr with rfl|hr
        · let id:=(put t item).1
          obtain ⟨value,key,mem⟩:=decoded V nd id y hid
          have size:=itemWidth L width correct item y hitem id
          have code : NativeParseInfo.flag (nextPass mode V side) y=(if side id then 1 else 0) := by
            cases mode with
            | runs => simp [NativeParseInfo.flag,nextPass,mem,key]
            | pairs => simp [NativeParseInfo.flag,nextPass,nosample rfl]
          change leafOK _ _ _ (entry width side (item,id))
          simp only [leafOK,entry,value,key,code,true_and]
          split <;> simpa [MeasuredSpliceCompanion.decode,NativeOrderedLookup.parts] using size
        · exact ih (put t item).2 ys hrest htail r hr

private theorem wordTable (dec : ℕ→ParseSymbol) (x : Table) :
    NativeFragmentEndpoint.words dec (tree x)=(flatten x).map (fun e=>dec e.2) := by
  cases x with
  | none => rfl
  | some t =>
    rw [show flatten (some t)=t.contents by simp [flatten]]
    change NativeContextRead.word dec (SignatureArena.encode t)=
      (MeasuredSequence.Tree.contents t).map (fun e=>dec e.2)
    induction t with
    | leaf e m => rfl
    | two h c m a b ia ib =>
      simp [SignatureArena.encode,NativeContextRead.word,MeasuredSequence.Tree.contents,ia,ib]
    | three h c m a b d ia ib id =>
      simp [SignatureArena.encode,NativeContextRead.word,MeasuredSequence.Tree.contents,ia,ib,id,List.append_assoc]

private theorem decodePack (V : List ParseSymbol) (t : Table) (rs : List Item) (ss : List ParseSymbol)
    (spell : spells V (pack t rs).1 ss) :
    (namedRows t rs).map (fun r=>vocDec V r.2)=ss := by
  induction rs generalizing t ss with
  | nil => cases spell;rfl
  | cons item rest ih =>
    change List.Forall₂ (fun i a=>V[i]?=some a) ((put t item).1::(pack (put t item).2 rest).1) ss at spell
    cases spell with
    | cons h ht =>
      rw [namedRows,List.map_cons,ih (put t item).2 _ ht]
      simp [vocDec,h]

private theorem extendWords {L V : List ParseSymbol} {ids : List ℕ} {ss : List ParseSymbol}
    (pre : L <+: V) (spell : spells L ids ss) : spells V ids ss := by
  rcases pre with ⟨suffix,rfl⟩
  induction spell with
  | nil => exact .nil
  | cons h _ ih =>
    refine .cons ?_ ih
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp h).1]
    exact h

private theorem built (L V : List ParseSymbol) (width : ℕ→ℕ)
    (nd : V.Nodup) (correct : ∀i x,L[i]?=some x → width i=x.spell.length)
    (mode : Pass) (side : ℕ→Bool) (nosample : mode=.pairs → ∀i,side i=false)
    (t : Table) (rs : List Item) (ss : List ParseSymbol)
    (items : List.Forall₂ (fun x y=>target L x=some y) rs ss)
    (names : spells V (pack t rs).1 ss) :
    let x:=splice orderOps none 0 0 (build width side (namedRows t rs))
    (∀n∈x,PreparedParseContexts.faithful (nextPass mode V side) (vocDec V) (vocName V)
      (SignatureArena.encode n)) ∧ NativeFragmentEndpoint.words (vocDec V) (tree x)=ss := by
  let op:=nextPass mode V side
  let y:=build width side (namedRows t rs)
  obtain ⟨sound,rows,valid⟩:=native_faithful_built_rows op (vocDec V) (vocName V) width side (namedRows t rs)
  have reset : flatten (splice orderOps none 0 0 y)=flatten y := by
    rw [(listSplice none y 0 0 (by simp [Sound]) sound).2]
    simp [flatten]
  dsimp only
  constructor
  · rw [native_faithful_by_entries,reset]
    exact valid (leaves L V width nd correct mode side nosample t rs ss items names)
  · rw [wordTable,reset]
    unfold y
    rw [rows,List.map_map]
    exact decodePack V t rs ss names

theorem solution : NativeMeasuredQueryPublication.Spec := by
  intro σ w U H B depth N j q mode η c d names nodes root done L' V s ready result
    align dir rowId room extended nd rowFrame retain
  obtain ⟨_,_,_,packed,_,measured,reg54,_,_,_,_,published,_,_,reg6,_⟩:=result
  obtain ⟨model,input,widths⟩:=ready.layer.names
  let rs:=q.rows mode
  let out:=symbols mode q.sideSet q.input
  let side:=flags q mode η c
  let op:=nextPass mode V side
  let x:=splice orderOps none 0 0 (build q.width side (namedRows q.table rs))
  have noBit : mode=.pairs → ∀i,side i=false := by
    intro eq i
    subst mode
    rfl
  have semantics : List.Forall₂ (fun x y=>target q.names x=some y) rs out :=
    native_parse_items_decode mode q.names q.sideSet q.side q.ids q.input model.2.1 input ready.layer.partition
  obtain ⟨good,spelling⟩:=built q.names V q.width nd widths mode side noBit q.table rs out semantics
    (extendWords extended packed)
  obtain ⟨kind,half⟩:=nextMode mode V side
  have gate : (observe d).mem 54=root := reg54
  have count : (q.rows mode).length=(symbols mode q.sideSet q.input).length := semantics.length_eq
  refine ⟨B,depth,q.top+names,nodes,q.work,x,done,observe d,?_⟩
  dsimp only
  rw [kind,←align]
  refine ⟨ready.retain.arena.1,reg6.symm.trans_le room,measured,good,spelling,?_,retain⟩
  rw [gate,half,←count]
  rw [dir,rowId] at published
  intro i
  exact (rowFrame i).trans (published i)
