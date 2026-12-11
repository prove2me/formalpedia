-- Prove2me | solution 1 for DynApproxIdx.Main.native_publish_errata_depth_handles
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T20:52:20.027732+00:00
-- url     : https://prove2.me/submissions/f58450cd-2dae-4696-9e9a-a8422c28aa9a

import Definitions.hex_7b.hex_58.Def_DynApproxIdx_Main_NativeErrataDepthHandlePass
import Theorems.hex_8e.hex_1e.Thm_DynApproxIdx_Main_native_start_errata_preorder_walk
import Theorems.hex_f1.hex_92.Thm_DynApproxIdx_Main_native_walk_errata_catalog_handles_with_routing_fields
import Theorems.hex_3a.hex_c5.Thm_DynApproxIdx_Main_native_publish_and_stage_errata_raw_handle
import Theorems.hex_fe.hex_3b.Thm_DynApproxIdx_Main_native_stage_errata_corrected_handle

open DynApproxIdx.Main DynApproxIdx.Main.NativeErrataDepthHandlePass DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeErrataCatalogVisit (layout)
open DynApproxIdx.Main.NativeErrataRoutedWalkStart (ordered)
open DynApproxIdx.Main.NativePackedSymbolRouting (buckets projection)
set_option maxHeartbeats 1500000

theorem solution : NativeErrataDepthHandlePass.Spec := by
  constructor
  · intro R frame g n bank dest hold rawStage correctedStage bs ids trace I J s ready
    obtain ⟨a,u,ab,prepare,start,table,ui,uo,heapU⟩:=native_start_errata_preorder_walk.1 R frame g n bank dest bs trace s
      ready.route
    obtain ⟨b,v,bb,visitRaw,last,valid,vi,vo⟩:=native_walk_errata_catalog_handles_with_routing_fields.1 R frame
      (buckets g n) (projection g n) bank dest bs ids (ordered g n bs) (raw hold rawStage) (raw hold rawStage)
      (rawSubCost bs) rawPivotCost I u (ready.rawPass u start table heapU)
    let w:=v.put 41 0
    have nonzero : 0 < R := by have := ready.route.limits.2.1;omega
    have reset : BEval R rewind v 1 w := .set (by exact nonzero)
    have preserve (j : ℕ) (away : j≠41) : w.mem j=v.mem j := by simp [w,NatState.put,Function.update_of_ne away]
    have wStart : layout frame dest (buckets g n) (projection g n) bank 0 (ordered g n bs).length w := by
      obtain ⟨p63,p3,p40,p41,p42,p43,p44⟩:=last
      exact ⟨(preserve 63 (by decide)).trans p63,(preserve 3 (by decide)).trans p3,(preserve 40 (by decide)).trans p40,
        by simp [w,NatState.put],(preserve 42 (by decide)).trans p42,(preserve 43 (by decide)).trans p43,(preserve 44 (by decide)).trans p44⟩
    obtain ⟨c,d,cb,visitCorrected,final,done,di,doo⟩:=native_walk_errata_catalog_handles_with_routing_fields.1 R frame
      (buckets g n) (projection g n) bank dest bs ids (ordered g n bs) (corrected correctedStage false) (corrected correctedStage true)
      (fun _=>46) (fun _=>41) J w (ready.correctedPass v w last valid wStart preserve)
    refine ⟨a+(b+(1+c)),d,?_,.seq prepare (.seq visitRaw (.seq reset visitCorrected)),final,done,
      di.trans (vi.trans ui),doo.trans (vo.trans uo)⟩
    unfold work
    omega
  · intro hold rawStage correctedStage
    have raw := native_publish_and_stage_errata_raw_handle.2 hold rawStage
    refine ⟨native_start_errata_preorder_walk.2,native_walk_errata_catalog_handles_with_routing_fields.2 _ _ raw raw,?_,
      native_walk_errata_catalog_handles_with_routing_fields.2 _ _
        (native_stage_errata_corrected_handle.2.2 correctedStage false) (native_stage_errata_corrected_handle.2.2 correctedStage true)⟩
    dsimp [rewind,Cmd.room,Expr.need]
    decide
