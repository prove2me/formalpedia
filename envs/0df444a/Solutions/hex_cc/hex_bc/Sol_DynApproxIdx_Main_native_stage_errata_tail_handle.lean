-- Prove2me | solution 1 for DynApproxIdx.Main.native_stage_errata_tail_handle
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T20:52:21.654326+00:00
-- url     : https://prove2.me/submissions/e48b5f1e-c07a-4dba-8eba-22563699a211

import Definitions.hex_e8.hex_0d.Def_DynApproxIdx_Main_NativeErrataStageTailHandle
import Theorems.hex_19.hex_f2.Thm_DynApproxIdx_Main_native_select_and_finish_errata_staging_queue
import Theorems.hex_7b.hex_be.Thm_DynApproxIdx_Main_native_queue_errata_tail_handle

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataStageTailHandle DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeErrataTaskStackIO (slot)
open DynApproxIdx.Main.NativeErrataResidentTaskStack (Resident descriptor)
open DynApproxIdx.Main.NativeErrataQueuePayload (result parameters)
open DynApproxIdx.Main.NativeErrataDivergenceEntries (rowAt vectorAt)

theorem solution : NativeErrataStageTailHandle.Spec := by
  constructor
  · intro back R frame k start ordered tag queue h ref db old x I s ready cfg out
    obtain ⟨floor,fit,offset,before⟩:=ready.limits
    obtain ⟨u,select,ptr,args,ui,uo,heapU⟩:=native_select_and_finish_errata_staging_queue.1 R frame k
      (parameters (descriptor x) queue old.length) s floor fit (by omega) ready.ptr rfl ready.values ready.config
    obtain ⟨a,v,ab,enq,frameV,cursor,queueV,newCount,bankV,rowsV,meaning,vi,vo,heapV⟩:=native_queue_errata_tail_handle.1
      back R frame start ordered tag queue h ref db old x I u (ready.input u ptr args heapU)
    obtain ⟨d,finish,frameD,total,di,doo,heapD⟩:=native_select_and_finish_errata_staging_queue.2.1 R frame k (result old x).length
      v floor fit (by omega) frameV ready.total newCount
    have count : (result old x).length≤old.length+1 := by unfold result;split <;> simp
    have queueLow := ready.queueLow
    have disjoint := ready.separate
    have keep (j : ℕ) (hi : start ≤ j) : d.mem j=v.mem j := heapD j (by omega) (by omega)
    refine ⟨12+(a+2),d,by omega,.seq select (.seq enq finish),frameD,(heapD _ (by omega) (by omega)).trans cursor,?_,total,
      ?_,?_,meaning,di.trans (vi.trans ui),doo.trans (vo.trans uo),?_⟩
    · intro i y seen j jb
      have bound := (List.getElem?_eq_some_iff.mp seen).choose
      have w : j<6 := jb
      have lo : queue ≤ slot queue i+j := by unfold slot;omega
      have hi : slot queue i+j < slot queue (old.length+1) := by unfold slot;omega
      exact (heapD _ (by omega) (by omega)).trans (queueV i y seen j jb)
    · intro j jb
      exact (keep _ (by change start ≤ start+12*db.length+j;omega)).trans (bankV j jb)
    · intro i y f seen
      obtain ⟨link,rows,vectors⟩:=rowsV i y f seen
      refine ⟨(keep _ (by change start ≤ start+12*db.length+i;omega)).trans link,?_,?_⟩
      · intro j jb
        exact (keep _ (by change start ≤ start+4*i+j;omega)).trans (rows j jb)
      · intro j jb
        exact (keep _ (by change start ≤ start+15*db.length+h.stride*i+j;omega)).trans (vectors j jb)
    · intro j lo aside other outside
      have no : j∉NativeErrataStageQueue.registers := by simp [NativeErrataStageQueue.registers];omega
      exact (heapD _ (by omega) other).trans ((heapV _ lo outside).trans (heapU _ no aside))
  · intro back stage
    exact native_select_and_finish_errata_staging_queue.2.2 stage _ (native_queue_errata_tail_handle.2 back)
