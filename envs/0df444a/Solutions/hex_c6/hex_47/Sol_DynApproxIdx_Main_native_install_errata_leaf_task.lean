-- Prove2me | solution 1 for DynApproxIdx.Main.native_install_errata_leaf_task
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T20:40:26.251868+00:00
-- url     : https://prove2.me/submissions/859ad6f5-7916-48df-8cde-b5b65cefc003

import Definitions.hex_54.hex_68.Def_DynApproxIdx_Main_NativeErrataLeafTask
import Theorems.hex_f2.hex_0e.Thm_DynApproxIdx_Main_native_save_and_restore_errata_call_frame
import Theorems.hex_a7.hex_90.Thm_DynApproxIdx_Main_native_publish_errata_catalog_at_offset

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataLeafTask DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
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

private theorem restoreFields (r : ℕ) (h : r∈args) : r < 63 := by simp [args] at h;omega
private theorem keepFields (r : ℕ) (h : r∈saved) : r < 63 := by simp [saved] at h;omega

private theorem sourceRegs {R input n : ℕ} (u : NatState) (p51 : u.mem 51=input) (p52 : u.mem 52=n)
    (ptr : input < R) (size : n < R) :
    ∃ d,BEval R source u 2 d ∧ d.mem 38=input ∧ d.mem 39=n ∧ d.input=u.input ∧ d.output=u.output ∧
      ∀ j,j≠38 → j≠39 → d.mem j=u.mem j := by
  let a:=u.put 38 input
  let d:=a.put 39 n
  have p52A : a.mem 52=n := by simpa [a,NatState.put] using p52
  have first : BEval R (.set 38 (reg 51)) u 1 a :=
    putValue (regVal u 51 _ (by decide) p51 ptr)
  have next : BEval R (.set 39 (reg 52)) a 1 d :=
    putValue (regVal a 52 _ (by decide) p52A size)
  refine ⟨d,.seq first (.seq next (.skip _)),by simp [d,a,NatState.put],by simp [d,NatState.put],rfl,rfl,?_⟩
  intro j u v
  simp [d,a,NatState.put,Function.update_of_ne u,Function.update_of_ne v]

theorem solution : NativeErrataLeafTask.Spec := by
  constructor
  · intro back R frame stack top input a prior xs s ready
    obtain ⟨floor,room⟩:=ready.frameFit
    obtain ⟨stackFit,topFit,inputFit,nFit,argsFit⟩:=ready.values
    obtain ⟨s59,s61,s63⟩:=ready.stackAt
    have regs (r : ℕ) (h : r∈saved) : r < 63 ∧ s.mem r < R := by
      refine ⟨keepFields r h,?_⟩
      simp only [saved,List.mem_cons,List.mem_nil_iff,or_false] at h
      rcases h with rfl | rfl
      · exact s59.symm ▸ stackFit
      · exact s61.symm ▸ topFit
    obtain ⟨u,park,parked,u63,ui,uo,heapU⟩:=native_save_and_restore_errata_call_frame.1 R frame 30 saved s
      floor (by exact room) s63 regs
    have snapshot : wordsAt u.mem (frame+30) [stack,top] := by simpa [saved,s59,s61] using parked
    have keepU (j : ℕ) (no : j < frame+30 ∨ frame+32 ≤ j) : u.mem j=s.mem j := heapU j no
    have q51 := (keepU 51 (Or.inl (by omega))).trans ready.sourceAt.1
    have q52 := (keepU 52 (Or.inl (by omega))).trans ready.sourceAt.2
    obtain ⟨v,read,v38,v39,vi,vo,heapV⟩:=sourceRegs (R:=R) u q51 q52 inputFit nFit
    have v63 := (heapV 63 (by decide) (by decide)).trans u63
    have argsV : wordsAt v.mem (frame+25) (header a) := by
      intro j jb
      have lim : j < 5 := jb
      exact (heapV _ (by omega) (by omega)).trans ((keepU _ (Or.inl (by omega))).trans (ready.argsAt j jb))
    obtain ⟨w,decode,vals,w63,wi,wo,heapW⟩:=restoreControls
      (R:=R) (frame:=frame) (k:=25) (rs:=args) (xs:=header a) floor (by change frame+25+5 < R;omega)
      v63 rfl (by decide) restoreFields argsFit argsV
    have wRegs : w.mem 59=a.arena ∧ w.mem 37=a.bank ∧ w.mem 49=a.origin ∧ w.mem 36=a.side ∧ w.mem 40=a.destination := by
      simpa [args,header] using vals
    have ht (j : ℕ) (large : 128 ≤ j) : w.mem j=u.mem j :=
      (heapW j (fun hj=>by have := restoreFields j hj;omega)).trans (heapV j (by omega) (by omega))
    have wReady : Decoded frame input xs.length a w := ⟨w63,(heapW 38 (by decide)).trans v38,
      (heapW 39 (by decide)).trans v39,wRegs.1,wRegs.2.1,wRegs.2.2.1,wRegs.2.2.2.1,wRegs.2.2.2.2⟩
    obtain ⟨e,emit,rows,posts,offset,e63,ei,eo,heapE⟩:=native_publish_errata_catalog_at_offset.1 back R frame
      a.arena a.bank a.origin a.side a.domain input a.destination prior xs w
      (ready.make w wReady (fun j lo no=>(ht j lo).trans (keepU j no)))
    have atStack : wordsAt e.mem (frame+30) [stack,top] := by
      intro j jb
      have lim : j < 2 := jb
      have onList : frame+30+j∈([frame+30,frame+31] : List ℕ) := by simp;omega
      have safe := ready.keep _ onList
      exact (heapE _ (by omega) (by omega) safe.1 safe.2).trans ((ht _ (by omega)).trans (snapshot j jb))
    have controlsFit (r : ℕ) (h : r∈([stack,top] : List ℕ)) : r < R := by simp at h;omega
    obtain ⟨d,final,restored,d63,di,doo,heapD⟩:=restoreControls
      (R:=R) (frame:=frame) (k:=30) (rs:=saved) (xs:=[stack,top]) floor (by exact room)
      e63 rfl (by decide) keepFields controlsFit atStack
    have stackD : d.mem 59=stack ∧ d.mem 61=top := by simpa [saved] using restored
    have same (j : ℕ) (b : 128 ≤ j) : d.mem j=e.mem j := heapD j (fun hj=>by have := keepFields j hj;omega)
    have body : BEval R program s (2+(2+(5+((14*xs.length+9)+2)))) d := .seq park (.seq read (.seq decode (.seq emit final)))
    refine ⟨d,by simpa only [show 2+(2+(5+((14*xs.length+9)+2)))=14*xs.length+20 by omega] using body,
      ⟨stackD.1,stackD.2,d63⟩,?_,?_,(same _ (by omega)).trans offset,di.trans (ei.trans (wi.trans (vi.trans ui))),
      doo.trans (eo.trans (wo.trans (vo.trans uo))),?_⟩
    · intro i x hx
      have lo := (ready.make w wReady (fun j h no=>(ht j h).trans (keepU j no))).project.keys.1
      obtain ⟨key,desc⟩:=rows i x hx
      exact ⟨(same _ (by omega)).trans key,(same _ (by omega)).trans desc⟩
    · intro i hi
      have countLo : 128 ≤ AnchorTerminalPostings.countCell a.arena (AnchorTerminalPostings.handle a.origin i a.side) := by
        unfold AnchorTerminalPostings.countCell RangeTableArenas.cell;omega
      refine ⟨(same _ countLo).trans (posts i hi).1,?_⟩
      intro j jb
      have postLo : 128 ≤ AnchorCartesianRows.axis a.arena (AnchorTerminalPostings.handle a.origin i a.side) j := by
        unfold AnchorCartesianRows.axis RangeTableArenas.cell;omega
      exact (same _ postLo).trans ((posts i hi).2 j jb)
    · intro j low ne no footprint post
      exact (same j low).trans ((heapE j low ne footprint post).trans ((ht j low).trans (keepU j no)))
  · have s:=native_save_and_restore_errata_call_frame.2.2 30 saved keepFields
    have a:=native_save_and_restore_errata_call_frame.2.2 25 args restoreFields
    have moves : source.room := by dsimp [source,cmds,Cmd.room,Expr.need];decide
    exact ⟨s.1,moves,a.2,native_publish_errata_catalog_at_offset.2,s.2⟩
