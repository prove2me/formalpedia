-- Prove2me | solution 1 for DynApproxIdx.Main.native_run_single_window_for_long_pattern
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-10T22:58:16.528155+00:00
-- url     : https://prove2.me/submissions/34f678a0-c75c-4aaf-9cfd-f6f1d6d54f82

import Definitions.hex_54.hex_24.Def_DynApproxIdx_Main_NativeRunOverhangWindow
import Theorems.hex_52.hex_27.Thm_DynApproxIdx_Main_native_overhang_query_uses_one_short_window
import Theorems.hex_12.hex_5e.Thm_DynApproxIdx_Main_native_exact_short_window_reporting
import Theorems.hex_e5.hex_b7.Thm_DynApproxIdx_Main_native_emit_buffered_query_answer

open DynApproxIdx.Main DynApproxIdx.Main.NativeRunOverhangWindow DynApproxIdx.Main.RangeTree.RAM
open DynApproxIdx.Main.NativeApproximateWindow (answers within)
open DynApproxIdx.Main.NativeEmitQueryBuffer (chosen)
open DynApproxIdx.Main.NativeApproximatePath (Anchor scratch)
set_option maxRecDepth 8192

theorem solution : NativeRunOverhangWindow.Spec := by
  constructor
  · intro R q da db ta tb k name inv P T rows κ s ready
    obtain ⟨floor,space⟩:=ready.buffer
    obtain ⟨dd,dt,h,script⟩:=ready.bounds
    obtain ⟨hard,longer,nFit⟩:=ready.shape
    let out:=answers k P T κ 0 T.length
    have budget : T.length-0≤P.length+3*k := by omega
    obtain ⟨c,u,cb,scan,amount,payload,ui,uo,heapU⟩:=native_exact_short_window_reporting.1.1 R q da db ta tb k 0 T.length name inv
      P T rows κ s floor space dd dt h (by omega) script hard le_rfl budget ready.parse ready.anchor ready.args
    obtain ⟨_,count,valid,correct⟩:=native_overhang_query_uses_one_short_window k P T κ hard longer
    have count' : out.length≤k := count
    have mode := ready.anchor
    have tmp : s.mem 37=q := mode.temp
    have ptr : u.mem 37=q := (heapU 37 (by decide) (Or.inl (by omega))).trans tmp
    have emit : NativeEmitQueryBuffer.Input R q out u :=
      ⟨floor,by omega,payload,ptr,amount,fun j h=>lt_of_le_of_lt (valid j h) nFit⟩
    obtain ⟨w,d,wb,code,di,doo,heapD⟩:=native_emit_buffered_query_answer.1 R q out (reportingKind κ) u emit
    have chosenLen : (chosen (reportingKind κ) out).length≤out.length := by
      unfold chosen
      split <;> simp
    have total : c+w≤work P.length k rows κ := by
      change c≤NativeApproximateWindow.work P.length k rows κ at cb
      unfold work
      omega
    refine ⟨c+w,d,chosen (reportingKind κ) out,total,.seq scan code,correct,di.trans ui,?_,?_⟩
    · rw [doo,uo]
    · intro j low safe
      refine (heapD _ (by omega) (by omega)).trans (heapU _ ?_ safe)
      simp [scratch,NativePersistentLCE.scratch,NativeLiteralSliceEqual.scratch,NativeLiteralSliceEqual.rowCells,
        NativeFragmentSplit.scratch,NativeFragmentEndpoint.scratch,NativeContextRead.scratch]
      omega
  · intro κ
    exact ⟨native_exact_short_window_reporting.1.2,native_emit_buffered_query_answer.2 _⟩
