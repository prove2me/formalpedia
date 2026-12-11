-- Prove2me | solution 1 for DynApproxIdx.Main.native_init_errata_depth_bucket_pass
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T20:46:56.976256+00:00
-- url     : https://prove2.me/submissions/7ee1908b-af82-4541-bf96-21f5e01f0d0a

import Definitions.hex_cc.hex_a4.Def_DynApproxIdx_Main_NativeErrataDepthPassSetup
import Theorems.hex_f2.hex_0e.Thm_DynApproxIdx_Main_native_save_and_restore_errata_call_frame

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataDepthPassSetup DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativeRopePrefix (value slot)
open DynApproxIdx.Main.NativePackedSymbolRouting (arenaEnd buckets projection queue nodes tags ranks other)
open DynApproxIdx.Main.NativeGroupAndRouteNumericTags (queueWords nodeWords)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)
open DynApproxIdx.Main.NativeErrataBucketPassStep (Cursor)
set_option maxHeartbeats 1500000

private theorem restoreControls {R frame k : ℕ} {rs xs : List ℕ} {s : NatState}
    (space : 128 ≤ frame) (fit : frame+k+rs.length < R) (base : s.mem 63=frame)
    (eq : xs.length=rs.length) (nd : rs.Nodup) (range : ∀ r∈rs,r < 63) (values : ∀ x∈xs,x < R)
    (stored : wordsAt s.mem (frame+k) xs) :
    ∃ d,BEval R (NativeErrataCallFrame.restore k rs) s rs.length d ∧
      rs.map d.mem=xs ∧ d.mem 63=frame ∧ d.input=s.input ∧ d.output=s.output ∧
      (∀ j,j∉rs → d.mem j=s.mem j) := by
  obtain ⟨d,run,valuesD,baseD,ip,ot,preserve⟩:=native_save_and_restore_errata_call_frame.2.1 R frame k rs xs s
    space fit base eq nd range values stored
  refine ⟨d,run,?_,baseD,ip,ot,?_⟩
  · apply List.ext_getElem?
    intro i
    by_cases inRange : i < rs.length
    · have h : i < xs.length := by omega
      rw [List.getElem?_map,List.getElem?_eq_getElem inRange,List.getElem?_eq_getElem h]
      exact congrArg some (valuesD i rs[i] xs[i] (List.getElem?_eq_getElem inRange) (List.getElem?_eq_getElem h))
    · have h : ¬ i < xs.length := by omega
      rw [List.getElem?_map,List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]
      rfl
  · exact preserve

private def val (R : ℕ) (s : NatState) (e : Expr) (x : ℕ) : Prop := e.eval s.mem=x ∧ e.small R s.mem
private theorem regVal {R} (s : NatState) (r v : ℕ) (small : r < 64) (eq : s.mem r=v) (fit : v < R) :
    val R s (reg r) v := ⟨eq,Or.inl small,eq ▸ fit⟩
private theorem putValue {R r e s v} (h : val R s e v) : BEval R (.set r e) s 1 (s.put r v) := by
  rw [←h.1]
  exact .set h.2
private theorem addVal {R s e f a b} (u : val R s e a) (v : val R s f b) : val R s (e+f) (a+b) := by
  refine ⟨?_,u.2,v.2⟩
  change e.eval s.mem+f.eval s.mem=_
  rw [u.1,v.1]
private theorem mulVal {R s e f a b} (u : val R s e a) (v : val R s f b) : val R s (e*f) (a*b) := by
  refine ⟨?_,u.2,v.2⟩
  change e.eval s.mem*f.eval s.mem=_
  rw [u.1,v.1]

private theorem roomAt {R g n : ℕ} (u : NatState) (gReg : u.mem 6=g) (size : u.mem 15=n) (lo : 128 ≤ g)
    (hi : arenaEnd g n < R) (factor : ℕ) (small : factor ≤ 7) :
    val R u (NativeErrataDepthPassSetup.address factor) (g+36+factor*n) := by
  unfold arenaEnd nodes queue buckets projection other ranks tags queueWords nodeWords at hi
  exact addVal (addVal (regVal u 6 _ (by decide) gReg (by omega)) (⟨rfl,by change 36 < R;omega⟩ : val R u 36 36))
    (mulVal ⟨rfl,by change factor < R;omega⟩ (regVal u 15 _ (by decide) size (by omega)))

private theorem rootCount {start : ℕ} {bs : List WeightedGroups.Item} {j : NativeErrataRoutingBuild.Job}
    {trace : List NativeErrataRoutingBuild.Job} (walk : NativeErrataRoutingLog.Visits start bs [j] trace) :
    1 < (NativeErrataRoutingBuild.data trace).length ∧ (NativeErrataRoutingBuild.data trace)[1]! = j.1.count := by
  cases walk with
  | step => simp [NativeErrataRoutingBuild.data,NativeErrataRoutingNode.Task.words]

private theorem readVal {R s e addr word} (loc : val R s e addr) (high : 128 ≤ addr)
    (atAddr : s.mem addr=word) (fit : word < R) : val R s (.load e) word := by
  refine ⟨(congrArg s.mem loc.1).trans atAddr,loc.2,?_,?_⟩
  · rw [loc.1]
    exact Or.inr high
  · rwa [loc.1,atAddr]

private theorem finish {R frame g n bank b : ℕ} (s : NatState)
    (gLo : 128 ≤ g) (area : arenaEnd g n < R) (bankFit : bank < R) (bFit : b < R)
    (gReg : s.mem 6=g) (size : s.mem 15=n) (base : s.mem 63=frame) (selected : s.mem (g+13)=bank)
    (bucketsAt : s.mem (queue g n+1)=b) : ∃ d,BEval R install s 5 d ∧ Cursor frame (buckets g n) 0 (projection g n) bank b d ∧
      d.mem 6=g ∧ d.input=s.input ∧ d.output=s.output ∧ ∀ j,128 ≤ j → d.mem j=s.mem j := by
  have bounds := area
  unfold arenaEnd nodes queue buckets projection other ranks tags queueWords nodeWords at bounds
  have shapeP : projection g n=g+36+3*n := by unfold projection other ranks tags;omega
  have shapeB : buckets g n=g+36+4*n := by unfold buckets;rw [shapeP];omega
  have shapeQ : queue g n=g+36+7*n := by unfold queue;rw [shapeB];omega
  let a:=s.put 40 (buckets g n)
  let u:=a.put 41 0
  let v:=u.put 42 (projection g n)
  let w:=v.put 43 bank
  let d:=w.put 44 b
  have one : BEval R (.set 40 (NativeErrataDepthPassSetup.address 4)) s 1 a :=
    putValue (shapeB.symm ▸ roomAt s gReg size gLo area 4 (by decide))
  have two : BEval R (.set 41 0) a 1 u := .set (by change 0 < R;omega)
  have three : BEval R (.set 42 (NativeErrataDepthPassSetup.address 3)) u 1 v :=
    putValue (shapeP.symm ▸ roomAt u (by simpa [u,a,NatState.put] using gReg)
      (by simpa [u,a,NatState.put] using size) gLo area 3 (by decide))
  have v6 : v.mem 6=g := by simpa [v,u,a,NatState.put] using gReg
  have vHeap (j : ℕ) (lo : 128 ≤ j) : v.mem j=s.mem j := by
    simp [v,u,a,NatState.put,Function.update_of_ne (by omega : j≠40),Function.update_of_ne (by omega : j≠41),
      Function.update_of_ne (by omega : j≠42)]
  have control : val R v (slot 13) (g+13) := addVal (regVal v 6 _ (by decide) v6 (by omega))
    (⟨rfl,by change 13 < R;omega⟩ : val R v 13 13)
  have four : BEval R (.set 43 (value 13)) v 1 w :=
    putValue (readVal control (by omega) ((vHeap _ (by omega)).trans selected) bankFit)
  have w6 : w.mem 6=g := by simpa [w,NatState.put] using v6
  have w15 : w.mem 15=n := by simpa [w,v,u,a,NatState.put] using size
  have ptr : val R w (NativeErrataDepthPassSetup.address 7+1) (queue g n+1) := by
    rw [shapeQ]
    exact addVal (roomAt w w6 w15 gLo area 7 (by decide)) (⟨rfl,by change 1 < R;omega⟩ : val R w 1 1)
  have qHigh : 128 ≤ queue g n+1 := by rw [shapeQ];omega
  have fit : w.mem (queue g n+1)=b := by
    have no : queue g n+1≠43 := by omega
    simpa [w,NatState.put,Function.update_of_ne no] using (vHeap _ qHigh).trans bucketsAt
  have last : BEval R (.set 44 (.load (NativeErrataDepthPassSetup.address 7+1))) w 1 d :=
    putValue (readVal ptr qHigh fit bFit)
  refine ⟨d,.seq one (.seq two (.seq three (.seq four (.seq last (.skip _))))),?_,?_,rfl,rfl,?_⟩
  · have carry : d.mem 63=frame := by simpa [d,w,v,u,a,NatState.put] using base
    exact ⟨carry,by simp [d,w,v,u,a,NatState.put],by simp [d,w,v,u,NatState.put],by simp [d,w,v,NatState.put],
      by simp [d,w,NatState.put],by simp [d,NatState.put]⟩
  · simpa [d,w,NatState.put] using v6
  · intro j low
    simpa [d,w,NatState.put,Function.update_of_ne (by omega : j≠43),Function.update_of_ne (by omega : j≠44)] using vHeap j low

theorem solution : NativeErrataDepthPassSetup.Spec := by
  constructor
  · intro R frame g n bank bs trace s floor room gLo area bankFit sizeFit addr tbl count selected visit log
    have allHi := area
    unfold arenaEnd nodes queue buckets projection other ranks tags queueWords nodeWords at allHi
    have found : s.mem (queue g n+1)=bs.length := by
      obtain ⟨valid,parse⟩:=rootCount visit
      exact (log 1 valid).trans parse
    have sg : wordsAt s.mem (frame+32) [g] := by
      intro i ib
      change i < 1 at ib
      have zero : i=0 := by omega
      subst i
      simpa using tbl
    obtain ⟨u,first,gotG,u63,ui,uo,heapU⟩:=restoreControls
      (R:=R) (frame:=frame) (k:=32) (rs:=[6]) (xs:=[g]) floor (by change frame+32+1 < R;omega)
      addr rfl (by decide) (by intro j b;simp at b;omega) (by intro j b;simp at b;omega) sg
    have u6 : u.mem 6=g := by simpa using gotG
    have sizeAt : u.mem (frame+34)=n := (heapU _ (by simp <;> omega)).trans count
    have sn : wordsAt u.mem (frame+34) [n] := by
      intro i ib
      change i < 1 at ib
      have zero : i=0 := by omega
      subst i
      simpa using sizeAt
    obtain ⟨v,second,gotN,v63,vi,vo,heapV⟩:=restoreControls
      (R:=R) (frame:=frame) (k:=34) (rs:=[15]) (xs:=[n]) floor (by exact room)
      u63 rfl (by decide) (by intro j b;simp at b;omega) (by intro j b;simp at b;omega) sn
    have v15 : v.mem 15=n := by simpa using gotN
    have high (j : ℕ) (lo : 128 ≤ j) : v.mem j=s.mem j :=
      (heapV j (by simp;omega)).trans (heapU j (by simp;omega))
    have v6 := (heapV 6 (by decide)).trans u6
    have loQueue : 128 ≤ queue g n+1 := by unfold queue buckets projection other ranks tags;omega
    obtain ⟨d,run,regs,d6,di,doo,frame⟩:=finish v gLo area bankFit sizeFit v6 v15 v63
      ((high _ (by omega)).trans selected) ((high _ loQueue).trans found)
    exact ⟨d,.seq first (.seq second run),regs,d6,di.trans (vi.trans ui),doo.trans (vo.trans uo),
      fun j lo=>(frame j lo).trans (high j lo)⟩
  · have body : install.room := by dsimp [install,NativeErrataDepthPassSetup.address,value,slot,cmds,Cmd.room,Expr.need];decide
    exact ⟨(native_save_and_restore_errata_call_frame.2.2 32 [6] (by simp)).2,
      (native_save_and_restore_errata_call_frame.2.2 34 [15] (by simp)).2,body⟩
