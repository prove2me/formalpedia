-- Prove2me | solution 1 for DynApproxIdx.Main.native_reorder_errata_job_log_by_preorder
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T20:34:57.009296+00:00
-- url     : https://prove2.me/submissions/b5e4b22f-fb09-4bc2-bd99-76b14fc884e5

import Definitions.hex_2f.hex_58.Def_DynApproxIdx_Main_NativeErrataJobScatter
import Theorems.hex_13.hex_20.Thm_DynApproxIdx_Main_native_scatter_errata_job_record

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataJobScatter DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativeErrataJobScatterRow (position)
open DynApproxIdx.Main.NativeErrataJobOrder (center)
open DynApproxIdx.Main.NativeErrataRoutingBuild (Job data)
open DynApproxIdx.Main.NativeErrataRoutingNode (Task)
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

private theorem queueLen (qs : List Job) : (data qs).length=3*qs.length := by
  induction qs with
  | nil => rfl
  | cons q qs ih => change (q.1.words++data qs).length=3*(qs.length+1);simp [Task.words,ih];omega
private theorem dropData (xs : List Job) (i : ℕ) : (data xs).drop (3*i)=data (xs.drop i) := by
  induction i generalizing xs with
  | zero => simp
  | succ i ih =>
    cases xs with
    | nil => simp [data]
    | cons x xs =>
      change (x.1.words++data xs).drop (3*(i+1))=data (xs.drop i)
      rw [List.drop_append]
      have h : x.1.words.length=3 := rfl
      rw [List.drop_eq_nil_of_le (by rw [h];omega),List.nil_append,h,show 3*(i+1)-3=3*i by omega,ih]


private theorem expectedPosition {root : ℕ} {expected : List Job}
    (dense : expected.map center=List.range' root expected.length 4)
    (j : ℕ) (x : Job) (at_ : expected[j]?=some x) :
    position root x=j := by
  have read : (expected.map center)[j]?=some (center x)  := by rw [List.getElem?_map,at_];rfl
  have bound := (List.getElem?_eq_some_iff.mp at_).choose
  rw [dense,List.getElem?_range' bound] at read
  have place : center x=root+4*j := (Option.some.inj read).symm
  unfold position
  change (center x-root)/4=j
  rw [place,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ (by decide)]

private theorem indexExists {root : ℕ} {expected : List Job}
    (dense : expected.map center=List.range' root expected.length 4) (x : Job) (mem : x∈expected) :
    expected[position root x]?=some x := by
  obtain ⟨j,hb,hit⟩:=List.getElem_of_mem mem
  have at_ : expected[j]?=some x := by rw [List.getElem?_eq_getElem hb,hit]
  rwa [expectedPosition dense j x at_]

private theorem wordsAll (xs : List Job) (m : ℕ→ℕ) (base : ℕ)
    (each : ∀ j x,xs[j]?=some x → wordsAt m (base+3*j) x.1.words) :
    wordsAt m base (data xs) := by
  intro i hi
  have big : i < 3*xs.length := by simpa only [queueLen] using hi
  let j:=i/3
  let k:=i%3
  have ib : j < xs.length := by dsimp [j];omega
  have kb : k < 3 := by dsimp [k];omega
  have plus : 3*j+k=i := by dsimp [j,k];omega
  let x:=xs[j]
  have y : xs[j]?=some x := List.getElem?_eq_getElem ib
  have cut : xs.drop j=x::xs.drop (j+1) := List.drop_eq_getElem_cons ib
  have cells : (data xs).drop (3*j)=x.1.words++data (xs.drop (j+1)) := by rw [dropData,cut];rfl
  have within : k < x.1.words.length := kb
  have sym : (data xs)[i]?=some x.1.words[k] := by
    have dep:=congrArg (fun z : List ℕ=>z[k]?) cells
    rwa [List.getElem?_drop,plus,List.getElem?_append_left within,List.getElem?_eq_getElem within] at dep
  have read := each j x y k within
  rw [Nat.add_assoc,plus,getElem!_pos x.1.words k within] at read
  rw [getElem!_pos (data xs) i hi,(List.getElem?_eq_some_iff.mp sym).choose_spec]
  exact read

private theorem carry {R queue dest root log expected s d}
    (ready : Input R queue dest root log expected s) (f : Frame dest expected.length s d) :
    Input R queue dest root log expected d := by
  have ⟨q,n,o,r⟩:=ready.registers
  have lo:=ready.dstLo
  have qLo:=ready.queueLo
  have apart:=ready.apart
  refine ⟨qLo,ready.queueHi,lo,ready.dstHi,apart,ready.rootHi,ready.fields,ready.shape,ready.perm,?_,
    ⟨(f 40 (by decide) (Or.inl (by omega))).trans q,(f 42 (by decide) (Or.inl (by omega))).trans n,
      (f 43 (by decide) (Or.inl (by omega))).trans o,(f 44 (by decide) (Or.inl (by omega))).trans r⟩⟩
  intro j hj
  have fits : j < 3*log.length := by simpa only [queueLen] using hj
  have outside : queue+j∉scratch := by simp [scratch,NativeErrataJobScatterRow.scratch];omega
  exact (f _ outside (by omega)).trans (ready.queued j hj)

private theorem nextJob {xs rest : List Job} (x : Job) (i : ℕ) (tail : xs.drop i=x::rest) :
    xs[i]?=some x := by
  have h:=congrArg (fun z : List Job=>z[0]?) tail
  simpa [List.getElem?_drop] using h

private theorem scan {R queue dest root log expected} (pending done : List Job) (s : NatState)
    (ready : Input R queue dest root log expected s) (split : done++pending=log)
    (cursor : s.mem 41=done.length)
    (pop : ∀x∈done,wordsAt s.mem (dest+3*position root x) x.1.words) :
    ∃ (cost : ℕ) (d : NatState),cost ≤ 10*pending.length+1 ∧ BEval R loop s cost d ∧
      wordsAt d.mem dest (data expected) ∧ d.mem 41=log.length ∧ d.input=s.input ∧ d.output=s.output ∧
      Frame dest expected.length s d := by
  have lo:=ready.dstLo
  have hi:=ready.dstHi
  have high:=ready.queueHi
  have count:=ready.perm.length_eq
  induction pending generalizing done s with
  | nil =>
    have eq : done=log := by simpa using split
    have vi:=regVal (R:=R) s 41 done.length (by decide) cursor (by rw [eq];omega)
    have vn:=regVal (R:=R) s 42 log.length (by decide) ready.registers.2.1 (by omega)
    have stop : BEval R loop s 1 s := .stop ⟨vi.2,vn.2⟩ (by rw [vi.1,vn.1,eq])
    refine ⟨1,s,by simp,stop,wordsAll expected s.mem dest ?_,by rwa [←eq],rfl,rfl,fun _ _ _=>rfl⟩
    intro j x h
    have source : x∈done := by rw [eq];exact ready.perm.mem_iff.mpr (List.mem_of_getElem? h)
    simpa [expectedPosition ready.shape j x h] using pop x source
  | cons x rest ih =>
    let i:=done.length
    have lim : i < log.length := by have l:=congrArg List.length split;simp at l;change done.length < log.length;omega
    have tail : log.drop i=x::rest := by rw [←split];simp [i]
    have hit := nextJob x i tail
    have tag := ready.fields x (List.mem_of_getElem? hit)
    have xIn : x∈expected := ready.perm.mem_iff.mp (List.mem_of_getElem? hit)
    have ix := indexExists ready.shape x xIn
    have xf := (List.getElem?_eq_some_iff.mp ix).choose
    have fit : dest+3*(position root x)+3 < R := by omega
    obtain ⟨q,sz,dst,rt⟩:=ready.registers
    have model : NativeErrataJobScatterRow.Input R queue dest root i log x s :=
      ⟨ready.queueLo,high,lo,fit,ready.rootHi,tag,hit,ready.queued,q,cursor,dst,rt⟩
    obtain ⟨u,put,found,ip,ot,preserve⟩:=native_scatter_errata_job_record.1 R queue dest root i log x s model
    have cu : u.mem 41=i := (preserve 41 (by decide) (Or.inl (by omega))).trans cursor
    let v:=u.put 41 (i+1)
    have a : val R u (reg 41+1) (i+1) := by
      refine ⟨?_,(regVal u 41 i (by decide) cu (by omega)).2,by change 1 < R;omega⟩
      change u.mem 41+1=_
      rw [cu]
    have step : BEval R (incr 41) u 1 v := putValue a
    have temp (j : ℕ) (no : j≠41) : v.mem j=u.mem j := by simp [v,NatState.put,Function.update_of_ne no]
    have good (j : ℕ) (lo : 128 ≤ j) : j∉NativeErrataJobScatterRow.scratch := by
      simp [NativeErrataJobScatterRow.scratch]
      omega
    have frame : Frame dest expected.length s v := by
      intro j no off
      have neq : j≠41 := by rintro rfl;exact no (by decide)
      have ex : j∉NativeErrataJobScatterRow.scratch := fun h=>no (Finset.mem_insert_of_mem h)
      exact (temp j neq).trans (preserve j ex (by omega))
    have placed (y : Job) (mem : y∈done++[x]) : wordsAt v.mem (dest+3*position root y) y.1.words := by
      have wrap : y∈log := by
        rw [←split]
        simp only [List.mem_append,List.mem_singleton] at mem ⊢
        exact mem.imp id (fun e=>by rw [e];exact List.mem_cons_self ..)
      have someY:=indexExists ready.shape y (ready.perm.mem_iff.mp wrap)
      intro z zb
      have zFit : z < 3 := zb
      have atCellLo : 128 ≤ dest+3*position root y+z := by omega
      rw [temp _ (by omega)]
      by_cases same : position root y=position root x
      · rw [same,ix] at someY
        have eq := Option.some.inj someY
        subst y
        exact found z zb
      · exact (preserve _ (good _ atCellLo) (by omega)).trans
          (pop y ((List.mem_append.mp mem).resolve_right (fun k=>same (by rw [List.mem_singleton.mp k]))) z zb)
    have tailU : (done++[x])++rest=log := by rwa [List.append_assoc]
    have sizeU : v.mem 41=(done++[x]).length := by simp [v,NatState.put,i]
    obtain ⟨j,d,jb,continueRun,rows,final,di,doo,follow⟩:=ih (done++[x]) v (carry ready frame) tailU sizeU placed
    have vi:=regVal (R:=R) s 41 i (by decide) cursor (by omega)
    have vn:=regVal (R:=R) s 42 log.length (by decide) sz (by omega)
    refine ⟨1+(8+1)+j,d,?_,.more ⟨vi.2,vn.2⟩ (by rw [vi.1,vn.1];exact lim) (.seq put step) continueRun,
      rows,final,di.trans ip,doo.trans ot,fun z no out=>(follow z no out).trans (frame z no out)⟩
    simp
    omega

theorem solution : NativeErrataJobScatter.Spec := by
  constructor
  · intro R queue dest root log expected s ready
    let u:=s.put 41 0
    have hi:=ready.dstHi
    have first : BEval R (.set 41 0) s 1 u := .set (by change 0 < R;omega)
    have seed : Frame dest expected.length s u := by
      intro j no _
      have neq : j≠41 := by rintro rfl;exact no (by decide)
      simp [u,NatState.put,Function.update_of_ne neq]
    obtain ⟨j,d,jb,run,rows,cur,ip,ot,keep⟩:=scan log [] u (carry ready seed) rfl (by simp [u,NatState.put]) (by simp)
    exact ⟨1+j,d,by omega,.seq first run,rows,cur,ip,ot,fun k no rg=>(keep k no rg).trans (seed k no rg)⟩
  · have seed : (Cmd.set 41 0).room := by dsimp [Cmd.room,Expr.need];decide
    have next : (incr 41).room := by dsimp [incr,Cmd.room,Expr.need];decide
    exact ⟨seed,⟨by decide,by decide⟩,native_scatter_errata_job_record.2,next⟩
