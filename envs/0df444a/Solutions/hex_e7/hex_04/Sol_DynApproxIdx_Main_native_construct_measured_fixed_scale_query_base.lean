-- Prove2me | solution 1 for DynApproxIdx.Main.native_construct_measured_fixed_scale_query_base
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-11T02:03:52.310423+00:00
-- url     : https://prove2.me/submissions/a6583756-874e-49b9-8ad9-2f94ebe22c5e

import Definitions.hex_62.hex_b4.Def_DynApproxIdx_Main_NativeConstructMeasuredQueryBase
import Theorems.hex_2f.hex_e6.Thm_DynApproxIdx_Main_native_bind_measured_query_base
import Theorems.hex_3e.hex_56.Thm_DynApproxIdx_Main_native_bind_whole_parse_tree_construction
import Theorems.hex_d8.hex_e0.Thm_DynApproxIdx_Main_native_compiled_parse_replacement
import Theorems.hex_ed.hex_9a.Thm_DynApproxIdx_Main_native_measure_sampled_query_layer_population
import Theorems.hex_e5.hex_c3.Thm_DynApproxIdx_Main_native_parse_replacement_tree
import Theorems.hex_72.hex_69.Thm_DynApproxIdx_Main_fixed_scale_query_arena_geometry

open DynApproxIdx.Main DynApproxIdx.Main.NativeConstructMeasuredQueryBase DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.OrderedNameTable (Table orderOps)
open DynApproxIdx.Main.NumericParsePass (pack models spells Item)
open DynApproxIdx.Main.NativeQueryLetterDescriptors (items)
open DynApproxIdx.Main.NativeReplacementTree (Row namedRows readyAt bitPlane entry build)
open DynApproxIdx.Main.NativeBuildQueryBase (tokenRows unitWidth runSide)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)
open DynApproxIdx.Main.NativeMeasuredSplice (Arena Enough Healthy rawMass)
open DynApproxIdx.Main.NativeCompiledParseEdit (allocated duration changed)
open DynApproxIdx.Main.FixedScaleQueryArena (arena limit frame widthPlane sourceA directory)
open DynApproxIdx.Main.NativeBindQueryIngress (named zeroSide names height)
open DynApproxIdx.Main.MeasuredSpliceCompanion (base)
set_option maxHeartbeats 3200000

private theorem namedIDs (t : Table) (xs : List Item) :
    (namedRows t xs).map Prod.snd=(pack t xs).1 := by
  induction xs generalizing t with
  | nil=>rfl
  | cons x xs ih=>simp only [namedRows,pack,List.map_cons,ih]

private theorem namedTags (t : Table) (xs : List Item) : (namedRows t xs).map Prod.fst=xs := by
  induction xs generalizing t with
  | nil=>rfl
  | cons x xs ih=>simp only [namedRows,List.map_cons,ih]

private theorem nameBounds {L : List ParseSymbol} {ids : List ℕ} {symbols : List ParseSymbol}
    (spelled : spells L ids symbols) : ∀id∈ids,id<L.length := by
  induction spelled with
  | nil => simp
  | cons h hs ih =>
    intro i hi
    rcases List.mem_cons.mp hi with rfl|hI
    · exact (List.getElem?_eq_some_iff.mp h).choose
    · exact ih i hI

private theorem letter (t : Table) (P : List ℕ) (r : Row) (incl : r∈tokenRows t P) :
    ∃ x,r.1=Item.make (.letter x) := by
  have h : r.1∈items P := by rw [←namedTags t (items P)];exact List.mem_map.mpr ⟨r,incl,rfl⟩
  obtain ⟨x,_,eq⟩:=List.mem_map.mp h
  exact ⟨x,eq.symm⟩

private theorem mass (rs : List Row) (letters : ∀r∈rs,∃x,r.1=Item.make (.letter x)) :
    rawMass (rs.map (entry unitWidth runSide))=rs.length := by
  induction rs with
  | nil=>rfl
  | cons r rs ih =>
    obtain ⟨x,e⟩:=letters r (by simp)
    simp only [List.map_cons,rawMass,List.sum_cons,List.length_cons] at *
    rw [ih (fun r hr=>letters r (by simp [hr]))]
    simp [entry,runSide,NativeReplacementTree.arity,NativeReplacementTree.unitWidth,e,MeasuredSpliceCompanion.decode,
      NativeOrderedLookup.parts,Nat.add_comm]

private theorem namedLength (w : ℕ→ℕ) (t : Table) (xs : List Item) :
    (NativeNumericBatch.named w t xs).length=6*xs.length := by
  have filledLen (x : Item) (id : ℕ) : (NativeNumericBatch.filled w x id).length=6 := by
    cases x with
    | keep id => rfl
    | make key => cases key <;> rfl
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih =>
    simp [NativeNumericBatch.named,filledLen,ih,Nat.mul_succ,Nat.add_comm]

private theorem rawReg {j : ℕ} (big : 128 ≤ j) :
    j∉NativeReplacementTree.regs ∧ j∉NativeMeasuredSplice.registers := by
  simp [NativeReplacementTree.regs,NativeMeasuredSplice.registers,SignatureArena.spliceRegisters,SignatureArena.splitRegisters,
    SignatureArena.joinWorkRegs]
  omega

theorem solution : NativeConstructMeasuredQueryBase.Spec := by
  constructor
  · intro R B U H top dict t L L' P s input a f
    obtain ⟨large,size,fit⟩:=input.size
    obtain ⟨bLow,bFit,df⟩:=input.radix
    obtain ⟨topFloor,allocation⟩:=input.range
    obtain ⟨topAt,frameAt,mAt⟩:=input.position
    obtain ⟨dictAt,unitAt,depthAt⟩:=input.frameAt
    let q:=named U H
    let bit:=zeroSide U H
    let rs:=tokenRows t P
    have rSize : rs.length=P.length := by
      have h := congrArg List.length (namedTags t (items P))
      simpa only [rs,tokenRows,List.length_map,items] using h
    have IDs : ∀r∈rs,r.2 < names U H := by
      intro r hr
      have found : r.2∈(pack t (items P)).1 := by
        rw [←namedIDs]
        exact List.mem_map.mpr ⟨r,hr,rfl⟩
      exact (nameBounds input.models.2.2.2 _ found).trans_le input.vocabulary
    have VU : U ≤ limit U H := by unfold limit;omega
    have hbound : H ≤ limit U H := by
      have bound : H ≤ NativePermanentEditLayout.start U H := by
        unfold NativePermanentEditLayout.start
        exact (by omega : H ≤ 96+2*H).trans (Nat.le_mul_of_pos_right _ (by omega))
      unfold limit NativePermanentEditLayout.inverse;omega
    have hf : 128 ≤ f := by dsimp [f,frame];omega
    have hwide : f+32<R := by dsimp [f,frame];omega
    have depthFit : height H+1<R := by unfold height;omega
    have nFit : names U H≤U := Nat.div_le_self _ _
    have layout : Enough a := by
      change B<R ∧ 128 ≤ limit U H ∧ limit U H ≤ 2*limit U H ∧
        base (2*limit U H) (limit U H)+32 ≤ 70*limit U H ∧
        70*limit U H+limit U H+1<R ∧ height H+1<R
      unfold base
      omega
    have qAbove : a.limit≤q := by dsimp [a,seed,arena,q,named];omega
    have bitAbove : a.limit≤bit := by dsimp [a,seed,arena,bit,zeroSide];omega
    have qFit : q+6*P.length<R := by dsimp [q,named];omega
    have bitFit : bit+names U H<R := by dsimp [bit,zeroSide];omega
    have endJobs : a.jobs+a.limit+1<f := by dsimp [a,seed,arena,f,frame,FixedScaleQueryArena.jobs];omega
    obtain ⟨u,bind,uf,ud,uq,ul,uFirst,uNext,ui,uo,uFrame⟩:=
      native_bind_measured_query_base.1 R U H P.length dict s large size fit df frameAt dictAt unitAt depthAt mAt
    have argsFit : ∀v∈[q,q+6*P.length,dict,bit,a.C,a.heightBound,a.jobs],v<R := by
      intro v member
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
      rcases member with h|h|h|h|h|h|h <;> rw [h] <;> (try dsimp [a,seed,arena,FixedScaleQueryArena.companion,FixedScaleQueryArena.jobs])
      all_goals omega
    obtain ⟨v,prepare,vf,vd,v57,v58,v44,v45,v47,v46,v48,v49,v59,v6,vi,vo,vFrame⟩:=
      native_bind_whole_parse_tree_construction.1 R f q (q+6*P.length) dict bit a.C a.heightBound a.jobs u hf (by omega)
        uf ud ul uq argsFit uFirst
    have before (i : ℕ) (hi : 128 ≤ i) (off : i≠f+4) (outside : ¬NativeBindMeasuredQueryBase.writes f i) :
        v.mem i=s.mem i := by
      have notReg : i∉NativeBindMeasuredQueryBase.regs := by simp [NativeBindMeasuredQueryBase.regs,NativeBindMeasuredQueryBase.values];omega
      exact (vFrame i hi off).trans (uFrame i notReg outside)
    have heapBefore (i : ℕ) (hi : 128 ≤ i) (lo : i<f) : v.mem i=s.mem i :=
      before i hi (by omega) (by unfold NativeBindMeasuredQueryBase.writes;omega)
    have heapAfter (i : ℕ) (hi : f+29 ≤ i) : v.mem i=s.mem i :=
      before i (by omega) (by omega) (by unfold NativeBindMeasuredQueryBase.writes;omega)
    have compLayout (p : ℕ) (hp : p < a.limit) (j : ℕ) (hj : j ≤ 22) :
        128 ≤ base a.C p+j ∧ base a.C p+j < f := by
      have flo := layout.2.1
      have left := layout.2.2.1
      have right := layout.2.2.2.1
      unfold base at *
      omega
    have original : Healthy .runs a top v.mem ∅ := by
      refine ⟨by simp,?_,?_⟩
      · intro p hp
        obtain ⟨left,right⟩:=compLayout p hp 0 (by decide)
        rw [heapBefore _ (by omega) (by omega)]
        exact input.virgin.2.1 p hp
      · intro p lo hp
        obtain ⟨left,right⟩:=compLayout p hp 19 (by decide)
        rw [heapBefore _ left right]
        exact input.virgin.2.2 p lo hp
    have extract : NativeCompiledParseEdit.Input .runs a top q bit none 0 0 unitWidth runSide rs ∅ v := by
      have sizeR : rs.length+2<R := by rw [rSize];omega
      have zeroSmall : 0<R := by omega
      refine {
        arena := layout
        start := topFloor
        capacity := allocation
        bufferBeyond := qAbove
        sideBeyond := bitAbove
        bufFit := by rw [rSize];exact qFit
        bitFit := by change bit<R;omega
        rowsFit := sizeR
        count := ?_
        cut := zeroSmall
        remove := zeroSmall
        text := ?_
        height := ?_
        sourceKind := by simp [MeasuredSequence.flatten]
        sound := ?_
        oldTree := v44
        oldReady := original
        rootReady := trivial
        entries := ?_
        bits := ?_
        inputWords := ?_
        reg6 := v6.trans ((uFrame 6 (by decide) (by unfold NativeBindMeasuredQueryBase.writes;omega)).trans topAt)
        reg45 := v45
        reg46 := v46
        reg47 := v47
        reg48 := v48
        reg49 := v49
        reg57 := by rw [rSize];exact v57
        reg58 := v58
        reg59 := v59
      }
      · change 0+rs.length<R
        rw [rSize]
        omega
      · change 0+rawMass (rs.map (entry unitWidth runSide))<R
        rw [mass rs (letter t P),rSize]
        omega
      · change 2*Nat.log 2 (0+rs.length+1)≤height H
        simpa [rSize] using input.measures
      · simp [MeasuredSequence.Sound]
      · intro r hr
        have id := IDs r hr
        obtain ⟨ch,rLetter⟩:=letter t P r hr
        refine ⟨?_,by change r.2+1<R;omega,by change bit+r.2<R;omega⟩
        simp only [entry,runSide,Bool.false_eq_true,if_false,NativeReplacementTree.arity,NativeReplacementTree.unitWidth,rLetter]
        change 1 < B ∧ 1 < B ∧ 1 < B
        omega
      · intro r hr
        have id := IDs r hr
        rw [heapAfter _ (by dsimp [bit,zeroSide,f,frame];omega)]
        exact input.zeroBits r.2 id
      · change wordsAt v.mem q (NativeReplacementTree.buffer unitWidth (namedRows t (items P)))
        rw [native_parse_replacement_tree.1.2.2]
        intro i hi
        rw [heapBefore _ (by dsimp [q,named];omega) (by
          have h : (NativeNumericBatch.named unitWidth t (items P)).length=6*P.length := by
            rw [namedLength]
            simp [items]
          dsimp [q,named,f,frame] at *
          omega)]
        exact input.namedRows i hi
    obtain ⟨work,nodes,d,done,build,time,alloc,_,final,di,doo,frameD⟩:=
      (native_compiled_parse_replacement .runs a top q bit none 0 0 unitWidth runSide rs ∅).2.1 v extract
    have boundNodes : top+nodes ≤ a.limit := by exact (Nat.add_le_add_left alloc _).trans allocation
    have lowFrame : ¬changed a top (top+nodes) 63 := by
      have notReg : 63∉NativeReplacementTree.regs ∧ 63∉NativeMeasuredSplice.registers := by simp [NativeReplacementTree.regs,NativeMeasuredSplice.registers,SignatureArena.spliceRegisters,SignatureArena.splitRegisters,SignatureArena.joinWorkRegs]
      have first := layout.2.2.1
      have second := layout.2.2.2.1
      have floor := layout.2.1
      unfold changed NativeMeasuredSplice.touched base at *
      simp [notReg.1,notReg.2]
      omega
    have highEnd (i : ℕ) (hi : f ≤ i) : ¬changed a top (top+nodes) i := by
      have notReg := rawReg (j:=i) (by omega)
      have endComp := layout.2.2.2.1
      unfold changed NativeMeasuredSplice.touched base at *
      simp [notReg.1,notReg.2]
      omega
    have record (i : ℕ) (hi : f ≤ i) (neq : i≠f+4) : d.mem i=u.mem i :=
      (frameD _ (highEnd i hi)).trans (vFrame _ (by omega) neq)
    have counts := native_measure_sampled_query_layer_population .runs a top nodes done unitWidth runSide rs d final
    have root : (d.mem 54=0 ∧ P=[]) ∨ (128 ≤ d.mem 54 ∧ d.mem 54+13 ≤ top+nodes ∧ d.mem (d.mem 54+12)=P.length) := by
      rcases counts with h|h
      · exact .inl ⟨h.1,List.length_eq_zero_iff.mp (rSize.symm.trans (h.2 ▸ rfl))⟩
      · exact .inr ⟨h.1,h.2.1,h.2.2.trans rSize⟩
    refine ⟨23+(10+work),nodes,done,d,by dsimp only [rs] at time;omega,alloc,.seq bind (.seq prepare build),final,?_,?_,?_,?_,root,
      di.trans (vi.trans ui),doo.trans (vo.trans uo),?_⟩
    · exact (frameD 63 lowFrame).trans vf
    · exact (frameD _ (highEnd _ (by omega))).trans vd
    · intro i hi
      have bound : i<4 := hi
      exact (record _ (by omega) (by omega)).trans (uFirst i hi)
    · intro i hi
      exact (record _ (by omega) (by omega)).trans (uNext i hi)
    · intro i hi neq safe other
      exact (frameD _ other).trans (before i hi neq safe)
  · exact ⟨native_bind_measured_query_base.2,⟨native_bind_whole_parse_tree_construction.2,
      (native_compiled_parse_replacement .runs ⟨0,0,0,0,0,0⟩ 0 0 0 none 0 0 unitWidth runSide [] ∅).1⟩⟩
