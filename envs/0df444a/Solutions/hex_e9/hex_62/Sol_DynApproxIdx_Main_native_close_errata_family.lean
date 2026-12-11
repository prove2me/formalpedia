-- Prove2me | solution 1 for DynApproxIdx.Main.native_close_errata_family
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T22:59:20.655924+00:00
-- url     : https://prove2.me/submissions/84bd90e3-c5b3-44a9-87f3-702cda98fa2a

import Definitions.hex_27.hex_01.Def_DynApproxIdx_Main_NativeErrataCloseFamily
import Theorems.hex_f2.hex_0e.Thm_DynApproxIdx_Main_native_save_and_restore_errata_call_frame
import Theorems.hex_9d.hex_18.Thm_DynApproxIdx_Main_native_push_errata_child_queues
import Theorems.hex_78.hex_7f.Thm_DynApproxIdx_Main_native_errata_family_staging_order

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataCloseFamily DynApproxIdx.Main.RangeTree.RAM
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


open DynApproxIdx.Main.NativeErrataTaskStackIO (slot)
open DynApproxIdx.Main.NativeErrataChildQueues (Queue Valid finalOrder)
open DynApproxIdx.Main.NativeErrataResidentTaskStack (Resident Stored)

private theorem regSmall (r : ℕ) (h : r∈([59,61] : List ℕ)) : r<63 := by simp at h;omega

theorem solution : NativeErrataCloseFamily.Spec := by
  constructor
  · intro edit R frame base budget lowerReach reach db qs pending s ready children
    obtain ⟨floor,fit,baseLo,finalFit⟩:=ready.bounds
    have vals (j : ℕ) (h : j∈[base,pending.length]) : j<R := by simp at h;unfold slot at finalFit;omega
    obtain ⟨u,restore,controls,u63,ui,uo,heapU⟩:=restoreControls
      (R:=R) (frame:=frame) (k:=30) (rs:=[59,61]) (xs:=[base,pending.length]) floor fit ready.frameReg rfl (by decide)
      regSmall vals ready.stackAt
    have regs : u.mem 59=base ∧ u.mem 61=pending.length := by simpa using controls
    have same (j : ℕ) (low : 128 ≤ j) : u.mem j=s.mem j := heapU _ (fun h=>by have := regSmall j h;omega)
    have old : Stored base u pending := fun i x hx j jb=>(same _ (by unfold slot;omega)).trans (ready.stackContents i x hx j jb)
    have queues (q : Queue) (h : q∈qs) : Valid R frame base (NativeErrataChildQueues.total qs+pending.length) u q := by
      obtain ⟨lo,cap,distinct,headFit,headOff,header,data,values⟩:=ready.queueData q h
      exact ⟨lo,cap,distinct,headFit,headOff,fun j jb=>(same _ (by omega)).trans (header j jb),
        fun i x hx j jb=>(same _ (by unfold slot;omega)).trans (data i x hx j jb),values⟩
    obtain ⟨d,push,final,data,di,doo,heapD⟩:=native_push_errata_child_queues.1 R frame base qs pending u
      floor (by omega) baseLo finalFit ⟨regs.1,regs.2,u63⟩ old queues
    rw [ready.queueOffsets] at push
    have sequence : finalOrder qs pending=children++pending := by simp [children,finalOrder]
    refine ⟨d,.seq restore push,sequence ▸ final,sequence ▸ data,?_,di.trans ui,doo.trans uo,?_⟩
    · simpa [children] using native_errata_family_staging_order.2 edit budget lowerReach reach db qs [] ready.active ready.queueTasks
    · intro j low off
      exact (heapD _ low off).trans (same _ low)
  · exact ⟨(native_save_and_restore_errata_call_frame.2.2 30 [59,61] regSmall).2,native_push_errata_child_queues.2 _⟩
