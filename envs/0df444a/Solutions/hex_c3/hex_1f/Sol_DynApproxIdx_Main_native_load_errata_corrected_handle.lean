-- Prove2me | solution 1 for DynApproxIdx.Main.native_load_errata_corrected_handle
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T20:38:57.287365+00:00
-- url     : https://prove2.me/submissions/db8789fe-74d5-4488-949d-5cc093b2620c

import Definitions.hex_76.hex_85.Def_DynApproxIdx_Main_NativeErrataCorrectedHandle
import Theorems.hex_f2.hex_0e.Thm_DynApproxIdx_Main_native_save_and_restore_errata_call_frame
import Theorems.hex_8a.hex_2d.Thm_DynApproxIdx_Main_native_load_errata_subtree_rank_range
import Theorems.hex_ed.hex_59.Thm_DynApproxIdx_Main_native_load_errata_rank_bucket

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataCorrectedHandle DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)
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

private theorem small (pivot : Bool) (r : ℕ) (h : r∈controls pivot) : r < 63 := by
  cases pivot <;> simp [controls] at h <;> omega

private theorem prepare {R frame table start bank : ℕ} (pivot : Bool) (s : NatState) (ready : Input pivot R frame table start bank s) :
    ∃ d,BEval R (NativeErrataCallFrame.restore 42 (controls pivot)) s 3 d ∧ Ready pivot frame table start bank d ∧
      d.input=s.input ∧ d.output=s.output ∧ Frame s d := by
  obtain ⟨floor,room⟩:=ready.bounds
  obtain ⟨tFit,sFit,bFit⟩:=ready.values
  have args (v : ℕ) (h : v∈([table,start,bank] : List ℕ)) : v < R := by simp at h;omega
  have unique : (controls pivot).Nodup := by cases pivot <;> decide
  obtain ⟨d,run,values,base,di,doo,hold⟩:=restoreControls
    (R:=R) (frame:=frame) (k:=42) (rs:=controls pivot) (xs:=[table,start,bank]) floor (by exact room)
    ready.ptr rfl unique (small pivot) args ready.stored
  have picked : d.mem (if pivot then 40 else 3)=table ∧ d.mem 42=start ∧ d.mem 43=bank := by
    simpa [controls] using values
  exact ⟨d,run,⟨base,picked.1,picked.2.1,picked.2.2⟩,di,doo,fun j lo=>hold j (fun h=>by have := small pivot j h;omega)⟩

theorem solution : NativeErrataCorrectedHandle.Spec := by
  refine ⟨?_,?_,?_⟩
  · intro R frame table start bank queue j bs ids trace job s ready decode off n group
    obtain ⟨u,prep,regs,ui,uo,preserve⟩:=prepare false s ready
    obtain ⟨cost,d,cb,run,rank,count,len,_,_,_,words,di,doo,done⟩:=native_load_errata_subtree_rank_range.1
      R table start bank queue j bs ids trace job u (decode u regs preserve)
    have base := (done 63 (by decide)).trans regs.1
    have frame : Frame s d := by
      intro k lo
      have no : k∉NativeErrataSubtreeRanks.scratch := by simp [NativeErrataSubtreeRanks.scratch];omega
      exact (done k no).trans (preserve k lo)
    exact ⟨3+cost,d,by omega,.seq prep run,base,rank,count.trans len,words,len,di.trans ui,doo.trans uo,frame⟩
  · intro R frame table start bank i bs ids s ready decode off n group
    obtain ⟨u,prep,regs,ui,uo,preserve⟩:=prepare true s ready
    obtain ⟨d,run,tag,count,ptr,data,len,di,doo,done⟩:=native_load_errata_rank_bucket.1
      R table start bank i bs ids u (decode u regs preserve)
    have base := (done 63 (by decide)).trans regs.1
    have frame : Frame s d := by
      intro k lo
      have no : k∉NativeErrataBucketInput.scratch := by simp [NativeErrataBucketInput.scratch];omega
      exact (done k no).trans (preserve k lo)
    exact ⟨d,.seq prep run,base,ptr,count.trans len,tag,data,len,di.trans ui,doo.trans uo,frame⟩
  · intro pivot
    have restore:=(native_save_and_restore_errata_call_frame.2.2 42 (controls pivot) (small pivot)).2
    exact ⟨restore,by cases pivot;exact native_load_errata_subtree_rank_range.2;exact native_load_errata_rank_bucket.2⟩
