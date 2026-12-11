-- Prove2me | solution 1 for DynApproxIdx.Main.native_stage_errata_corrected_handle
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T20:50:19.506898+00:00
-- url     : https://prove2.me/submissions/ff4e7209-2e9d-4cae-b8ad-f064e23fceae

import Definitions.hex_26.hex_f9.Def_DynApproxIdx_Main_NativeErrataStageCorrectedHandle
import Theorems.hex_19.hex_f2.Thm_DynApproxIdx_Main_native_select_and_finish_errata_staging_queue
import Theorems.hex_5c.hex_68.Thm_DynApproxIdx_Main_native_queue_errata_corrected_handle

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataStageCorrectedHandle DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeErrataTaskStackIO (slot)
open DynApproxIdx.Main.NativeErrataResidentTaskStack (Resident descriptor)
open DynApproxIdx.Main.NativeErrataQueuePayload (result parameters)
open DynApproxIdx.Main.NativeErrataStageQueue (Selection)
open DynApproxIdx.Main.NativeNumericFormation (wordsAt)

private theorem stage {R frame k queue cap : ℕ} {old : List Resident} {x : Resident} {s : NatState} {pivot : Bool}
    (ready : Input R frame k queue old x s)
    (execute : ∀u,u.mem 63=frame → wordsAt u.mem (frame+46) (parameters (descriptor x) queue old.length) → Selection frame s u →
      ∃ (cost : ℕ) (v : NatState),cost≤cap ∧ BEval R (NativeErrataQueueCorrectedHandle.program pivot) u cost v ∧
        NativeErrataQueueCorrectedHandle.Queued frame queue old x u v) :
    ∃ (cost : ℕ) (d : NatState),cost≤cap+14 ∧ BEval R (program k pivot) s cost d ∧ Staged frame k queue old x s d := by
  obtain ⟨floor,fit,active⟩:=ready.limits
  obtain ⟨u,select,ptr,arguments,ui,uo,heapU⟩:=native_select_and_finish_errata_staging_queue.1 R frame k
    (parameters (descriptor x) queue old.length) s floor fit active ready.frameReg rfl ready.values ready.argsAt
  obtain ⟨a,v,ab,enq,frameV,queueV,newCount,vi,vo,heapV⟩:=execute u ptr arguments heapU
  obtain ⟨d,finish,frameD,total,di,doo,heapD⟩:=native_select_and_finish_errata_staging_queue.2.1 R frame k (result old x).length
    v floor fit active frameV ready.total newCount
  have count : (result old x).length≤old.length+1 := by unfold result;split <;> simp
  have queueLow := ready.queueLow
  have disjoint := ready.separate
  refine ⟨12+(a+2),d,by omega,.seq select (.seq enq finish),frameD,?_,total,
    di.trans (vi.trans ui),doo.trans (vo.trans uo),?_⟩
  · intro i y seen j jb
    have bound := (List.getElem?_eq_some_iff.mp seen).choose
    have w : j<6 := jb
    have lo : queue ≤ slot queue i+j := by unfold slot;omega
    have hi : slot queue i+j < slot queue (old.length+1) := by unfold slot;omega
    exact (heapD _ (by omega) (by omega)).trans (queueV i y seen j jb)
  · intro j low activeAway offCount outside
    have no : j∉NativeErrataStageQueue.registers := by simp [NativeErrataStageQueue.registers];omega
    exact (heapD _ (by omega) offCount).trans ((heapV _ low (by omega) outside).trans (heapU _ no activeAway))

theorem solution : NativeErrataStageCorrectedHandle.Spec := by
  refine ⟨?_,?_,?_⟩
  · intro R frame k table start bank logBase j queue bs ids trace job old x s ready decode
    apply stage (cap:=32) ready
    intro u ptr payload inputs
    obtain ⟨state,record,emit⟩:=decode u ptr payload inputs
    exact native_queue_errata_corrected_handle.1 R frame table start bank logBase j queue bs ids trace job old x u state record emit
  · intro R frame k table start bank i queue bs ids old x s ready decode
    apply stage (cap:=27) ready
    intro u ptr payload inputs
    obtain ⟨state,record,emit⟩:=decode u ptr payload inputs
    exact native_queue_errata_corrected_handle.2.1 R frame table start bank i queue bs ids old x u state record emit
  · intro k pivot
    exact native_select_and_finish_errata_staging_queue.2.2 k _ (native_queue_errata_corrected_handle.2.2 pivot)
