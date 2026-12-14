-- Prove2me | solution 1 for DynApproxIdx.Main.native_bounded_fallback_dispatch_short_run_conditional
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-14T00:22:01.171007+00:00
-- url     : https://prove2.me/submissions/f70268b3-bb6d-4a4d-a5d0-3f01c0c95094

import Definitions.hex_35.hex_5b.Def_DynApproxIdx_Main_NativeBoundedFallbackDispatchShortRunConditional
import Theorems.hex_cb.hex_9b.Thm_DynApproxIdx_Main_native_bounded_fallback_dispatch_short_entry_safe
import Theorems.hex_7a.hex_66.Thm_DynApproxIdx_Main_native_bounded_fallback_dispatch_short_physical_safe
import Theorems.hex_55.hex_6c.Thm_DynApproxIdx_Main_native_bounded_fallback_dispatch_code

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeBoundedFallbackDispatchShortRunConditional
open DynApproxIdx.Main.NativeBoundedFallbackDispatchCode
open DynApproxIdx.Main.NativeBoundedFallbackQueryInput (cutoff)
open DynApproxIdx.Main.NativeBoundedFallbackQueryPhysicalSafe (command)
open DynApproxIdx.Main.RangeTree.RAM
open DynBrooks

private theorem lengthCode (b : Block) (pc : ℕ) : (b.code pc).length=b.size := by
  induction b generalizing pc <;> simp [Block.code,Block.size, *] <;> omega

theorem solution : NativeBoundedFallbackDispatchShortRunConditional.Spec := by
  intro σ bits frame B top root inv a b tmp k x names P T tail κ s input short cutoffInput lengthInput wide hx hy queryWide R η pc commit c pcEq whole start
  let safeInput : NativeBoundedFallbackQueryRAMSafe.Input (cap σ) frame B top root inv a b tmp k x names P T tail κ s :=
    ⟨input.read,fun u args d16 d17 d37 d40 d48 d31 words frame =>
      input.snapshot u args d16 d17 d37 d40 d48 d31 words frame
        (by simpa [NativeBoundedFallbackQueryRAMConditional.cutoff] using short)⟩
  have hentry := native_bounded_fallback_dispatch_short_entry_safe σ bits frame B top root inv a b tmp k x names P T tail κ s
    safeInput rfl short cutoffInput lengthInput wide hx hy R η pc commit c pcEq whole start
  rcases hentry with ⟨cutState,ticks,hBE,hseven,hframe,hticks,hc1pc,hmatches,hbranchpc,hbranchin,hbranchout,hmem,hnotdone,hpeak,input2,matches2⟩
  let c1:=run R η c ticks
  let d:=run R η c1 (NativeBranchBoundedUnsigned.ticks (cutoff κ T.length k) P.length)
  let s2 : NatState := ⟨fun j=>(d.mem j).toNat,d.input,d.output⟩
  have hdispatch:=native_bounded_fallback_dispatch_code frame pc commit
  have hfrag:=hdispatch.2.2
  have hprefix : (NativeQueryPatternCutoff.program.emit.code pc).length=NativeQueryPatternCutoff.program.emit.size := lengthCode _ _
  have hlong : (longCommand.emit.code (longPc pc)).length=longCommand.emit.size := lengthCode _ _
  have hshort : ((shortCommand frame).emit.code (shortPc frame pc)).length=(shortCommand frame).emit.size := lengthCode _ _
  have hfull : (code frame pc commit).length =
      NativeQueryPatternCutoff.program.emit.size+3+longCommand.emit.size+1+
        (shortCommand frame).emit.size+1 := by
    change (NativeQueryPatternCutoff.program.emit.code pc ++
      NativeBranchBoundedUnsigned.code 8 7 0 (longPc pc) (shortPc frame pc) ++
      longCommand.emit.code (longPc pc) ++ [Instr.jmp commit] ++
      (shortCommand frame).emit.code (shortPc frame pc) ++ [Instr.jmp commit]).length = _
    simp only [List.length_append,List.length_cons,List.length_nil]
    rw [hprefix,hlong,hshort]
    simp [longCommand,shortCommand,longPc,shortPc,branchPc,NativeBranchBoundedUnsigned.code]
  have hbound : shortOffset+((shortCommand frame).emit.code (shortPc frame pc)).length≤(code frame pc commit).length := by
    rw [hfull,hshort]
    simp [NativeBoundedFallbackDispatchCode.shortOffset,NativeBoundedFallbackDispatchCode.longOffset,
      NativeBoundedFallbackDispatchCode.longCommand,NativeBoundedFallbackDispatchCode.longPc,
      NativeBoundedFallbackDispatchCode.branchPc,NativeBranchBoundedUnsigned.code]
  have hroute : At R (pc+shortOffset) ((shortCommand frame).emit.code (shortPc frame pc)) := by
    intro i hi
    have hwhole:=whole (shortOffset+i) (by omega)
    have hp:=hfrag i hi
    change R[(pc+shortOffset)+i]?=((shortCommand frame).emit.code (shortPc frame pc))[i]?
    calc
      R[(pc+shortOffset)+i]?=R[pc+(shortOffset+i)]? := by congr 1 <;> omega
      _=(code frame pc commit)[shortOffset+i]? := hwhole
      _=((shortCommand frame).emit.code (shortPc frame pc))[i]? := hp
  have hpcRoute : d.pc=pc+shortOffset := by
    change d.pc=pc+shortOffset
    simp only [d,c1,shortPc,shortOffset,NativeBoundedFallbackDispatchCode.shortPc,
      NativeBoundedFallbackDispatchCode.shortOffset,NativeBoundedFallbackDispatchCode.longPc,
      NativeBoundedFallbackDispatchCode.longOffset,NativeBoundedFallbackDispatchCode.branchPc,
      NativeBoundedFallbackDispatchCode.longCommand,NativeBoundedFallbackDispatchCode.shortCommand,
      NativeBranchBoundedUnsigned.code] at hbranchpc ⊢
    omega
  have hquery := native_bounded_fallback_dispatch_short_physical_safe σ bits frame B top root inv a b tmp k x names P T tail κ s2 input2 short queryWide R η pc commit d hpcRoute whole matches2
  rcases hquery with ⟨ticks2,out,q,hticks2,hanswer,hepc,hein,heout,hmatchesQ,hnd,hpeakQ⟩
  let e:=run R η d ticks2
  refine ⟨cutState,ticks,hBE,hseven,hframe,hticks,?_,?_,?_,?_,?_,?_,?_,?_,input2,matches2,?_⟩
  · simpa [c1] using hc1pc
  · simpa [c1] using hmatches
  · exact hpcRoute
  · simpa [d,c1] using hbranchin
  · simpa [d,c1] using hbranchout
  · simpa [d,c1] using hmem
  · simpa [d,c1] using hnotdone
  · simpa [d,c1] using hpeak
  · refine ⟨ticks2,out,q,hticks2,hanswer,?_⟩
    change e.pc=pc+shortOffset+(shortCommand frame).emit.size ∧ e.input=tail ∧
      e.output=c.output++out ∧ Matches q (view e) ∧
      (∀j<ticks2,¬IsCompleted R (run R η d j)) ∧
      ∀j≤ticks2,(run R η d j).coinPos=d.coinPos ∧ usedCells (run R η d j)≤usedCells d+j
    refine ⟨?_,?_,?_,?_,?_,hpeakQ⟩
    · simpa [e,d,shortOffset,shortCommand,NativeBoundedFallbackDispatchCode.shortOffset,
        NativeBoundedFallbackDispatchCode.shortCommand,NativeBoundedFallbackQueryPhysicalSafe.command] using hepc
    · simpa [e,d] using hein
    · calc
        e.output=d.output++out := by simpa [e] using heout
        _=s.output++out := by rw [hbranchout]
        _=c.output++out := by
          simpa [view] using congrArg (fun z : List ℕ => z++out) start.output.symm
    · simpa [e,d] using hmatchesQ
    · simpa [e,d] using hnd
