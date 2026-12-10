-- Prove2me | solution 1 for DynApproxIdx.Main.native_materialize_catalog_slice_window
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T17:39:59.257488+00:00
-- url     : https://prove2.me/submissions/3b93f6c2-03ab-49c2-8b4a-66802d491b8d

import Definitions.hex_61.hex_7c.Def_DynApproxIdx_Main_NativeCatalogSliceWindow
import Theorems.hex_bd.hex_16.Thm_DynApproxIdx_Main_native_step_catalog_slice_window
import Theorems.hex_ee.hex_14.Thm_DynApproxIdx_Main_native_clip_catalog_slice_descriptor

open DynApproxIdx.Main DynApproxIdx.Main.NativeCatalogSliceWindow DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativeCatalogSlice (Slice words)
open DynApproxIdx.Main.NativeAnchorKeyCompare (endpoint oriented)
open DynApproxIdx.Main.NativeCatalogSliceClip (clip)
open DynApproxIdx.Main.NativeCatalogSliceWindowStep (picked)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private def val (R : ℕ) (s : NatState) (e : Expr) (x : ℕ) : Prop :=
  e.eval s.mem=x ∧ e.small R s.mem
private theorem regVal {R} (s : NatState) (r v : ℕ) (small : r < 64) (eq : s.mem r=v) (fit : v < R) :
    val R s (reg r) v := ⟨eq,Or.inl small,eq ▸ fit⟩

private theorem putValue {R r e s v} (h : val R s e v) : BEval R (.set r e) s 1 (s.put r v) := by
  rw [←h.1]
  exact .set h.2



private theorem dataLength (xs : List Slice) : (data xs).length=6*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [data,words] at ih ⊢
    omega

private theorem dropData (xs : List Slice) (i : ℕ) : (data xs).drop (6*i)=data (xs.drop i) := by
  induction i generalizing xs with
  | zero => simp
  | succ i ih =>
    cases xs with
    | nil => simp [data]
    | cons x xs =>
      change (words x++data xs).drop (6*(i+1))=data (xs.drop i)
      rw [List.drop_append]
      have h : (words x).length=6 := rfl
      rw [List.drop_eq_nil_of_le (by rw [h];omega),List.nil_append,h,show 6*(i+1)-6=6*i by omega,ih]

private theorem atHead {src : ℕ} {xs rest : List Slice} {x : Slice} (s : NatState) (i : ℕ)
    (tail : xs.drop i=x::rest) (atAll : wordsAt s.mem src (data xs)) :
    wordsAt s.mem (src+6*i) (words x) := by
  intro j hj
  have sub : (data xs).drop (6*i)=words x++data rest := by rw [dropData,tail];rfl
  have t : (data xs)[6*i+j]?=some (words x)[j] := by
    have r := congrArg (fun z : List ℕ=>z[j]?) sub
    rw [List.getElem?_drop,List.getElem?_append_left hj,List.getElem?_eq_getElem hj] at r
    exact r
  have pos := (List.getElem?_eq_some_iff.mp t).choose
  have eval := (List.getElem?_eq_some_iff.mp t).choose_spec
  have h := atAll (6*i+j) pos
  rw [getElem!_pos (data xs) (6*i+j) pos,eval,←getElem!_pos (words x) j hj] at h
  simpa [Nat.add_assoc] using h

private theorem appendData (u v : List Slice) : data (u++v)=data u++data v := by simp [data,List.flatMap_append]

private def Frame (dst n : ℕ) (s d : NatState) : Prop :=
  ∀j,j ∉ NativeCatalogSliceWindow.scratch → (j < dst ∨ dst+6*n ≤ j) → d.mem j=s.mem j

private theorem carry {back R src dst l r xs s d} (input : Input back R src dst l r xs s)
    (f : Frame dst xs.length s d) : Input back R src dst l r xs d := by
  have destLo:=input.dstLo
  obtain ⟨srcReg,count,lo,hi,dstReg⟩:=input.registers
  refine ⟨input.srcLo,input.srcHi,destLo,input.dstHi,input.apart,input.ends,input.extentFit,?_,input.fields,
    ⟨(f 0 (by decide) (Or.inl (by omega))).trans srcReg,(f 1 (by decide) (Or.inl (by omega))).trans count,
      (f 2 (by decide) (Or.inl (by omega))).trans lo,(f 3 (by decide) (Or.inl (by omega))).trans hi,
      (f 4 (by decide) (Or.inl (by omega))).trans dstReg⟩⟩
  intro j hj
  have srcLo:=input.srcLo
  have sep:=input.apart
  rw [dataLength] at hj
  have safe : src+j ∉ NativeCatalogSliceWindow.scratch := by simp [NativeCatalogSliceWindow.scratch];omega
  exact (f _ safe (by omega)).trans (input.rows _ (by simpa only [dataLength] using hj))

private theorem mergeOutput {dst : ℕ} {old add : List Slice} {s d : NatState}
    (prior : wordsAt s.mem dst (data old)) (new : wordsAt d.mem (dst+6*old.length) (data add))
    (prefixFrame : ∀j,j < dst+6*old.length → 128 ≤ j → d.mem j=s.mem j) (low : 128 ≤ dst) :
    wordsAt d.mem dst (data (old++add)) := by
  rw [appendData]
  intro j within
  by_cases before : j < (data old).length
  · have fit : j < 6*old.length := by simpa only [dataLength] using before
    rw [prefixFrame _ (by omega) (by omega)]
    have get : (data old++data add)[j]! = (data old)[j]! := by
      rw [getElem!_pos (data old++data add) j within,getElem!_pos (data old) j before,List.getElem_append_left before]
    rw [get]
    exact prior j before
  · have beyond : (data old).length ≤ j := by omega
    have tail : j-(data old).length < (data add).length := by simp at within;omega
    have eq : dst+6*old.length+(j-(data old).length)=dst+j := by rw [dataLength] at beyond ⊢;omega
    have read := new (j-(data old).length) tail
    rw [eq] at read
    have shape : (data old++data add)[j]! = (data add)[j-(data old).length]! := by
      rw [getElem!_pos (data old++data add) j within,getElem!_pos (data add) (j-(data old).length) tail,List.getElem_append_right beyond]
    exact read.trans shape.symm

private theorem scan {back R src dst l r xs} (pending past : List Slice) (i seen : ℕ) (s : NatState)
    (ready : Input back R src dst l r xs s) (tail : xs.drop i=pending)
    (left : i+pending.length=xs.length) (bounded : seen+extent pending ≤ extent xs) (made : past.length ≤ i)
    (cursor : s.mem 5=i) (prefixLen : s.mem 6=seen) (written : s.mem 7=past.length)
    (placed : wordsAt s.mem dst (data past)) :
    let out:=past++window back pending (l-seen) (r-seen)
    ∃ (cost : ℕ) (d : NatState),cost ≤ 15*pending.length+1 ∧ BEval R (loop back) s cost d ∧
      wordsAt d.mem dst (data out) ∧ d.mem 7=out.length ∧ d.input=s.input ∧ d.output=s.output ∧ Frame dst xs.length s d := by
  intro out
  have srcHi := ready.srcHi
  have dstHi := ready.dstHi
  induction pending generalizing past i seen s with
  | nil =>
    have eq : i=xs.length := by simpa using left
    obtain ⟨_,cap,_,_,_⟩:=ready.registers
    have vi:=regVal (R:=R) s 5 i (by decide) cursor (by omega)
    have capVal:=regVal (R:=R) s 1 xs.length (by decide) cap (by omega)
    have run : BEval R (loop back) s 1 s := .stop ⟨vi.2,capVal.2⟩ (by rw [vi.1,capVal.1,eq])
    exact ⟨1,s,by simp,run,by simpa [out,window] using placed,by simpa [out,window] using written,rfl,rfl,fun _ _ _=>rfl⟩
  | cons x rest ih =>
    have ilim : i < xs.length := by simp at left;omega
    have head : x ∈ xs := List.mem_of_mem_drop (l:=xs) (i:=i) (by simp [tail])
    obtain ⟨ep,doc,fields⟩:=ready.fields x head
    have grows : seen+x.size+extent rest ≤ extent xs := by simpa [extent,Nat.add_assoc] using bounded
    have fits : seen+x.size < R := by have := ready.extentFit;omega
    have ⟨srcReg,count,loReg,hiReg,dstReg⟩:=ready.registers
    have vi:=regVal (R:=R) s 5 i (by decide) cursor (by omega)
    have capVal:=regVal (R:=R) s 1 xs.length (by decide) count (by omega)
    have sep : src+6*i+6 ≤ dst+6*past.length ∨ dst+6*past.length+6 ≤ src+6*i := by
      have := ready.apart
      omega
    have model : NativeCatalogSliceWindowStep.Input back R src dst l r i past.length seen x s :=
      ⟨ready.srcLo,by omega,ready.dstLo,by omega,sep,ready.ends.1,⟨ready.ends.2,fits⟩,ep,doc,fields,
        atHead s i tail ready.rows,srcReg,loReg,hiReg,dstReg,cursor,prefixLen,written⟩
    let slice:=picked back x l r seen
    obtain ⟨j,u,jb,body,emitted,ui,seenU,countU,ip,ot,preserve⟩:=native_step_catalog_slice_window.1
      back R src dst l r i past.length seen x s model
    have shape : slice.length ≤ 1 := by unfold slice picked;dsimp only;split <;>simp
    change (picked back x l r seen).length ≤ 1 at shape
    have full (j : ℕ) (ne : j∉NativeCatalogSliceWindow.scratch) (range : j < dst ∨ dst+6*xs.length ≤ j) : u.mem j=s.mem j :=
      preserve j ne (by omega)
    have inputU := carry ready full
    have tailU : xs.drop (i+1)=rest := by
      rw [←List.tail_drop,tail,List.tail_cons]
    have prior : wordsAt u.mem dst (data (past++slice)) :=
      mergeOutput placed emitted (fun j low high=>preserve j (by simp [NativeCatalogSliceWindow.scratch];omega) (Or.inl low)) ready.dstLo
    have nextCount : u.mem 7=(past++slice).length := by simpa using countU
    have restBudget : (past++slice).length ≤ i+1 := by
      rw [List.length_append]
      dsimp only [slice]
      omega
    have lf : i+1+rest.length=xs.length := by simp at left;omega
    obtain ⟨k,d,kb,restRun,all,countD,di,doo,fd⟩:=ih (past++slice) (i+1) (seen+x.size) u inputU tailU lf grows restBudget ui seenU nextCount prior
    have glue : out=past++slice++window back rest (l-(seen+x.size)) (r-(seen+x.size)) := by
      dsimp only [out]
      rw [window]
      simp only [slice,picked,Nat.sub_sub]
      split <;> simp [List.append_assoc]
    rw [glue]
    refine ⟨1+j+k,d,?_,.more ⟨vi.2,capVal.2⟩ (by rw [vi.1,capVal.1];exact ilim) body restRun,
      all,countD,di.trans ip,doo.trans ot,fun z no rg=>(fd z no rg).trans (full z no rg)⟩
    simp
    omega

private theorem seed {R dst n : ℕ} (s : NatState) (pos : 0 < R) :
    ∃ d,BEval R NativeCatalogSliceWindow.init s 3 d ∧ d.mem 5=0 ∧ d.mem 6=0 ∧ d.mem 7=0 ∧
      d.input=s.input ∧ d.output=s.output ∧ Frame dst n s d := by
  let a:=s.put 5 0
  let b:=a.put 6 0
  let d:=b.put 7 0
  have first : BEval R (.set 5 0) s 1 a := .set pos
  have second : BEval R (.set 6 0) a 1 b := .set pos
  have third : BEval R (.set 7 0) b 1 d := .set pos
  refine ⟨d,.seq first (.seq second (.seq third (.skip _))),
    by simp [d,b,a,NatState.put],by simp [d,b,NatState.put],by simp [d,NatState.put],rfl,rfl,?_⟩
  intro j no _
  have neq (r : ℕ) (mem : r∈NativeCatalogSliceWindow.scratch) : j≠r := fun eq=>no (eq ▸ mem)
  simp [d,b,a,NatState.put,Function.update_of_ne (neq 5 (by decide)),Function.update_of_ne (neq 6 (by decide)),
    Function.update_of_ne (neq 7 (by decide))]

private theorem physical : NativeCatalogSliceWindow.Physical := by
  constructor
  · intro back R src dst l r xs s ready out
    obtain ⟨u,prep,cur,len,written,ip,ot,keep⟩:=seed (R:=R) (dst:=dst) (n:=xs.length) s (by have := ready.srcHi;omega)
    obtain ⟨j,d,jb,run,pop,count,di,doo,frame⟩:=scan xs [] 0 0 u (carry ready keep) (by simp) (by simp) (by simp)
      (by simp) cur len written (by simp [wordsAt,data])
    refine ⟨3+j,d,by omega,.seq prep run,?_,?_,di.trans ip,doo.trans ot,fun k no rg=>(frame k no rg).trans (keep k no rg)⟩
    · simpa [out] using pop
    · simpa [out] using count
  · intro back
    have seed : NativeCatalogSliceWindow.init.room := by dsimp [NativeCatalogSliceWindow.init,cmds,Cmd.room,Expr.need];decide
    have step := native_step_catalog_slice_window.2 back
    have loopOk : (loop back).room := by
      exact ⟨⟨by decide,by decide⟩,step⟩
    exact ⟨seed,loopOk⟩

private theorem viewSize (back : Bool) (x : Slice) (ok : endpoint back x.doc.word.length x.start x.size) :
    (NativeCatalogSlice.view back x).length=x.size := by
  cases back <;> simp only [NativeCatalogSlice.view,oriented,endpoint,if_true,if_false,Bool.false_eq_true,List.length_take,
    List.length_reverse,List.length_drop] at * <;> omega

private theorem splitInterval (u v : List ℕ) (l r : ℕ) (ord : l≤r) :
    ((u++v).drop l).take (r-l) =
      (u.drop l).take (r-l) ++ (v.drop (l-u.length)).take (r-u.length-(l-u.length)) := by
  rw [←List.drop_take,List.take_append,List.drop_append,List.length_take]
  rw [show l-min r u.length=l-u.length by omega,List.drop_take,List.drop_take]

private theorem clipInterval (x : List ℕ) (l r : ℕ) (ord : l≤r) :
    (x.drop (min x.length l)).take (min x.length r-min x.length l)=(x.drop l).take (r-l) := by
  rw [←List.drop_take,←List.drop_take]
  by_cases first : x.length≤l
  · have high : x.length≤r := first.trans ord
    rw [Nat.min_eq_left first,Nat.min_eq_left high,List.take_length,List.take_of_length_le high]
    simp [List.drop_eq_nil_of_le first]
  · have low:l≤x.length:=by omega
    rw [Nat.min_eq_right low]
    by_cases second : x.length≤r
    · rw [Nat.min_eq_left second,List.take_length,List.take_of_length_le second]
    · rw [Nat.min_eq_right (by omega : r≤x.length)]

private theorem semantic : NativeCatalogSliceWindow.Semantic := by
  intro back xs
  induction xs with
  | nil => simp [spell,window]
  | cons x xs ih =>
    intro l r lr all
    have v := all x (List.mem_cons_self ..)
    have rest := ih (l-x.size) (r-x.size) (by omega) (fun y mem=>all y (List.mem_cons_of_mem _ mem))
    have width := viewSize back x v
    have useful := native_clip_catalog_slice_descriptor.1 back x (min x.size l) (min x.size r) (by omega) (by omega) v
    have cut := clipInterval (NativeCatalogSlice.view back x) l r lr
    rw [width] at cut
    have split := splitInterval (NativeCatalogSlice.view back x) (spell back xs) l r lr
    rw [width] at split
    by_cases positive : min x.size l < min x.size r
    · rw [window,if_pos positive]
      refine ⟨?_,by simpa using Nat.succ_le_succ rest.2.1,?_⟩
      · change NativeCatalogSlice.view back (clip back x (min x.size l) (min x.size r))++spell back (window back xs (l-x.size) (r-x.size)) =
          ((NativeCatalogSlice.view back x++spell back xs).drop l).take (r-l)
        rw [split,useful.1,cut,rest.1]
      · intro y mem
        rcases List.mem_cons.mp mem with rfl | inTail
        · exact useful.2
        · exact rest.2.2 y inTail
    · have nil : ((NativeCatalogSlice.view back x).drop l).take (r-l)=[] := by
        have eq : min x.size r=min x.size l := by omega
        rw [←cut,eq,Nat.sub_self,List.take_zero]
      rw [window,if_neg positive]
      refine ⟨?_,rest.2.1.trans (Nat.le_succ _),rest.2.2⟩
      change spell back (window back xs (l-x.size) (r-x.size)) = ((NativeCatalogSlice.view back x++spell back xs).drop l).take (r-l)
      rw [split,nil,List.nil_append,rest.1]

theorem solution : NativeCatalogSliceWindow.Semantic ∧ NativeCatalogSliceWindow.Physical := by
  exact ⟨semantic,physical⟩
