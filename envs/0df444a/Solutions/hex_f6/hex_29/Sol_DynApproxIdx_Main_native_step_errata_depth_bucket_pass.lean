-- Prove2me | solution 1 for DynApproxIdx.Main.native_step_errata_depth_bucket_pass
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T20:44:26.255879+00:00
-- url     : https://prove2.me/submissions/506884b7-b3b8-4f41-a880-180219fc7689

import Definitions.hex_f1.hex_73.Def_DynApproxIdx_Main_NativeErrataBucketPassStep
import Theorems.hex_f2.hex_0e.Thm_DynApproxIdx_Main_native_save_and_restore_errata_call_frame
import Theorems.hex_40.hex_5b.Thm_DynApproxIdx_Main_native_load_transform_errata_depth_bucket

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataBucketPassStep DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.RangeTree.RAM.Expr (reg)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)
open DynApproxIdx.Main.NativeErrataPayloadCommit (record)
open DynApproxIdx.Main.NativeErrataDivergenceEntries (rowAt vectorAt)
set_option maxHeartbeats 1500000

private theorem restoreControls {R frame k : ℕ} {rs xs : List ℕ} {s : NatState}
    (space : 128 ≤ frame) (fit : frame+k+rs.length < R) (base : s.mem 63=frame)
    (eq : xs.length=rs.length) (nd : rs.Nodup) (range : ∀ r∈rs,r < 63) (values : ∀ x∈xs,x < R)
    (stored : wordsAt s.mem (frame+k) xs) :
    ∃ d,BEval R (NativeErrataCallFrame.restore k rs) s rs.length d ∧
      rs.map d.mem=xs ∧ d.mem 63=frame ∧ d.input=s.input ∧ d.output=s.output ∧
      (∀ j,128 ≤ j → d.mem j=s.mem j) := by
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
  · intro j low
    exact preserve j (fun h=>by have := range j h;omega)

private theorem bump {R i : ℕ} (u : NatState) (was : u.mem 41=i) (fit : i+1 < R) :
    ∃ d,BEval R (incr 41) u 1 d ∧ d.mem 41=i+1 ∧ d.input=u.input ∧ d.output=u.output ∧
      ∀ j,j≠41 → d.mem j=u.mem j := by
  let d:=u.put 41 (i+1)
  have next : (reg 41+1).eval u.mem=i+1 := by change u.mem 41+1=_;rw [was]
  have ok : (reg 41+1).small R u.mem := ⟨⟨Or.inl (by decide),was.symm ▸ (by omega : i < R)⟩,by change 1 < R;omega⟩
  have eval : BEval R (incr 41) u 1 d := by rw [show d=u.put 41 ((reg 41+1).eval u.mem) from by rw [next]];exact .set ok
  exact ⟨d,eval,by simp [d,NatState.put],rfl,rfl,fun _ ne=>by simp [d,NatState.put,Function.update_of_ne ne]⟩

private theorem roomReg (r : ℕ) (h : r∈cursorRegisters) : r < 63 := by simp [cursorRegisters] at h;omega

theorem solution : NativeErrataBucketPassStep.Spec := by
  constructor
  · intro back edit R frame table i inTable start bank h bs ids ref db I s ready rows links vectors out
    obtain ⟨floor,space⟩:=ready.room
    obtain ⟨base,tableS,indexS,startS,bankS,totalS⟩:=ready.cursor
    obtain ⟨tFit,indexFit,startFit,bankFit,totalFit⟩:=ready.controlFit
    let cursor:=[inTable,i,start,bank,bs.length]
    have cursorS : cursorRegisters.map s.mem=cursor := by simp [cursorRegisters,cursor,tableS,indexS,startS,bankS,totalS]
    have vals (j : ℕ) (onList : j∈cursor) : j < R := by simp [cursor] at onList;omega
    have regsFit (j : ℕ) (onList : j∈cursorRegisters) : j < 63 ∧ s.mem j < R := by
      refine ⟨roomReg j onList,vals _ ?_⟩
      rw [←cursorS]
      exact List.mem_map.mpr ⟨j,onList,rfl⟩
    obtain ⟨u,stored,saved,baseU,ui,uo,heapU⟩:=native_save_and_restore_errata_call_frame.1
      R frame 0 cursorRegisters s floor (by change frame+0+5 < R;omega) base regsFit
    rw [cursorS,Nat.add_zero] at saved
    have held (j : ℕ) (outside : j < frame ∨ frame+5 ≤ j) : u.mem j=s.mem j := by
      exact heapU j (by simpa [cursorRegisters] using outside)
    have lower (j : ℕ) (small : j < 128) : u.mem j=s.mem j := held j (Or.inl (by omega))
    have cursorU : Cursor frame inTable i start bank bs.length u :=
      ⟨baseU,(lower 40 (by decide)).trans tableS,(lower 41 (by decide)).trans indexS,
        (lower 42 (by decide)).trans startS,(lower 43 (by decide)).trans bankS,(lower 44 (by decide)).trans totalS⟩
    obtain ⟨a,v,ab,transformed,amount,updated,baseV,recordV,refs,rowV,meaning,vi,vo,heapV⟩:=
      native_load_transform_errata_depth_bucket.1 back edit R frame table i inTable start bank h bs ids ref db I u
        (ready.decode u cursorU (fun j _ off=>held j off))
    obtain ⟨areaRow,areaLink,areaVector,areaScratch⟩:=ready.frameSeparate
    have apart:=ready.outputRecord
    have savedV : wordsAt v.mem frame cursor := by
      intro j jb
      change j < 5 at jb
      have before : frame+j < frame+24 := by omega
      have above : 128 ≤ frame+j := by omega
      have safe : NativeErrataTransformDepthBucket.Apart (frame+j) rows links vectors h.stride h.scratch db.length := by
        refine ⟨Or.inl ?_,Or.inl ?_,Or.inl ?_,Or.inl ?_⟩
        · change frame+j < h.rows+4*h.written;omega
        · change frame+j < h.links+h.written;omega
        · change frame+j < h.vectors+h.stride*h.written;omega
        · omega
      have beforeRecord : frame+j < record table i ∨ record table i+3 ≤ frame+j := by omega
      exact (heapV _ above (by omega) (by omega) (by omega) beforeRecord safe).trans (saved j jb)
    obtain ⟨w,backRun,outW,baseW,wi,wo,heapW⟩:=restoreControls
      (R:=R) (frame:=frame) (k:=0) (rs:=cursorRegisters) (xs:=cursor) floor (by change frame+0+5 < R;omega)
      baseV rfl (by decide) roomReg vals (by simpa using savedV)
    have cursorW : w.mem 40=inTable ∧ w.mem 41=i ∧ w.mem 42=start ∧ w.mem 43=bank ∧ w.mem 44=bs.length := by
      simpa [cursorRegisters,cursor] using outW
    obtain ⟨d,increase,next,di,doo,after⟩:=bump (R:=R) (i:=i) w cursorW.2.1 (by omega)
    have keep (j : ℕ) (hj : 128 ≤ j) : d.mem j=v.mem j := (after j (by omega)).trans (heapW j hj)
    have layout : Cursor frame inTable (i+1) start bank bs.length d :=
      ⟨(after 63 (by decide)).trans baseW,(after 40 (by decide)).trans cursorW.1,next,
        (after 42 (by decide)).trans cursorW.2.2.1,(after 43 (by decide)).trans cursorW.2.2.2.1,
        (after 44 (by decide)).trans cursorW.2.2.2.2⟩
    have loTable := ready.recordLow
    refine ⟨5+(a+(5+1)),d,by omega,.seq stored (.seq transformed (.seq backRun increase)),amount,
      (keep _ (by omega)).trans updated,layout,fun j jb=>(keep _ (by omega)).trans (recordV j jb),
      fun j jb=>(keep _ (by omega)).trans (refs j jb),?_,meaning,
      di.trans (wi.trans (vi.trans ui)),doo.trans (wo.trans (vo.trans uo)),?_⟩
    · intro j x f atRow
      obtain ⟨link,entry,vec⟩:=rowV j x f atRow
      refine ⟨(keep _ (by omega)).trans link,?_,?_⟩
      · intro k kb
        refine (keep _ ?_).trans (entry k kb)
        dsimp [rowAt,rows,NativeErrataDivergenceEntries.makeEntry]
        omega
      · intro k kb
        refine (keep _ ?_).trans (vec k kb)
        dsimp [vectorAt,vectors,NativeErrataDivergenceEntries.makeEntry]
        omega
    · intro j lo outside
      exact (keep j lo).trans ((heapV j lo outside.2.1 outside.2.2.1 outside.2.2.2.1 outside.2.2.2.2.1
        outside.2.2.2.2.2).trans (held j outside.1))
  · intro back
    have s:=native_save_and_restore_errata_call_frame.2.2 0 cursorRegisters roomReg
    have up : (incr 41).room := by dsimp [incr,Cmd.room,Expr.need];decide
    exact ⟨s.1,native_load_transform_errata_depth_bucket.2 back,s.2,up⟩
