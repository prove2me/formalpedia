-- Prove2me | solution 1 for DynApproxIdx.Main.native_bounded_fallback_dispatch_long_run
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T20:44:04.759602+00:00
-- url     : https://prove2.me/submissions/7b1aab14-70e8-4434-a3d4-d158be47f10f

import Definitions.hex_b2.hex_15.Def_DynApproxIdx_Main_NativeBoundedFallbackDispatchLongRun
import Theorems.hex_2c.hex_ba.Thm_DynApproxIdx_Main_native_bounded_fallback_dispatch_long_entry
import Theorems.hex_02.hex_39.Thm_DynApproxIdx_Main_native_bounded_fallback_dispatch_long_physical
import Theorems.hex_55.hex_6c.Thm_DynApproxIdx_Main_native_bounded_fallback_dispatch_code

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeBoundedFallbackDispatchLongRun
open DynApproxIdx.Main.NativeBoundedFallbackDispatchLongEntry
open DynApproxIdx.Main.NativeBoundedFallbackDispatchCode
open DynApproxIdx.Main.NativeBoundedFallbackDispatchLongPhysical
open DynApproxIdx.Main.NativeBoundedFallbackQueryInput (Input cutoff)
open DynApproxIdx.Main.NativeStreamingLongFallbackPhysicalFlag (program)
open DynApproxIdx.Main.RangeTree.RAM
open DynBrooks

private theorem lengthCode (b : Block) (pc : ℕ) : (b.code pc).length=b.size := by
  induction b generalizing pc <;> simp [Block.code,Block.size, *] <;> omega

theorem solution : NativeBoundedFallbackDispatchLongRun.Spec := by
  intro σ bits frame a b tmp root inv k n P T tail κ s input nEq long cutoffInput lengthInput wide longWide hx hy R η pc commit c pcEq whole start
  have hentry := native_bounded_fallback_dispatch_long_entry σ bits frame a b tmp root inv k n P T tail κ s input nEq long cutoffInput lengthInput wide hx hy R η pc commit c pcEq whole start
  rcases hentry with ⟨cutState,ticks,hBE,hseven,hframe,hticks,hc1pc,hmatches,hbranchpc,hbranchin,hbranchout,hmem,hnotdone,hpeak,input2,matches2⟩
  let c1 := run R η c ticks
  let d := run R η c1 (NativeBranchBoundedUnsigned.ticks (cutoff κ n k) P.length)
  let s2 : NatState := ⟨fun j=>(d.mem j).toNat,d.input,d.output⟩
  have hdispatch := DynApproxIdx.Main.native_bounded_fallback_dispatch_code frame pc commit
  have hfrag := hdispatch.2.1
  have hprefix : (NativeQueryPatternCutoff.program.emit.code pc).length=NativeQueryPatternCutoff.program.emit.size := lengthCode _ _
  have hlong : (longCommand.emit.code (longPc pc)).length=longCommand.emit.size := lengthCode _ _
  have hbound : longOffset+(longCommand.emit.code (longPc pc)).length≤(code frame pc commit).length := by
    simp [code,longOffset,longCommand,shortCommand,longPc,shortPc,branchPc,
      NativeBranchBoundedUnsigned.code,List.length_append,hprefix,hlong]
    omega
  have hroute : At R (pc+longOffset) (longCommand.emit.code (longPc pc)) := by
    intro i hi
    have hwhole := whole (longOffset+i) (by omega)
    have hp := hfrag i hi
    change R[(pc+longOffset)+i]?=(longCommand.emit.code (longPc pc))[i]?
    calc
      R[(pc+longOffset)+i]?=R[pc+(longOffset+i)]? := by congr 1 <;> omega
      _=(code frame pc commit)[longOffset+i]? := hwhole
      _=(longCommand.emit.code (longPc pc))[i]? := hp
  have hpcRoute : d.pc=pc+longOffset := by
    change d.pc=pc+longOffset
    simp only [d,c1,NativeBoundedFallbackDispatchCode.longPc,
      NativeBoundedFallbackDispatchCode.longOffset,NativeBoundedFallbackDispatchCode.branchPc,
      NativeBranchBoundedUnsigned.code] at hbranchpc ⊢
    omega
  have hwide : (8*((program).degree+1))*Nat.clog 2 (σ+3)≤bits := by
    simpa [NativeBoundedFallbackDispatchCode.longCommand] using longWide
  have hphysical := native_bounded_fallback_dispatch_long_physical σ bits frame a b tmp root inv k n P T tail κ s2 input2 nEq long hwide R η pc commit d hpcRoute whole matches2
  rcases hphysical with ⟨ticks2,hticks2,hanswer,hepc,hein,heout,hflag,hheap,hnd,hpeak2⟩
  let e := run R η d ticks2
  refine ⟨cutState,ticks,hBE,hseven,hframe,hticks,?_,?_,?_⟩
  · change c1.pc=pc+NativeQueryPatternCutoff.program.emit.size
    simpa [c1] using hc1pc
  · change Matches cutState (view c1)
    simpa [c1] using hmatches
  · change d.pc=pc+longOffset ∧ d.input=s.input ∧ d.output=s.output ∧
      (∀j,j≠8 → d.mem j=c1.mem j) ∧
      (∀j<NativeBranchBoundedUnsigned.ticks (cutoff κ n k) P.length,¬IsCompleted R (run R η c1 j)) ∧
      (∀j≤NativeBranchBoundedUnsigned.ticks (cutoff κ n k) P.length,
        (run R η c1 j).coinPos=c1.coinPos ∧ usedCells (run R η c1 j)≤usedCells c1+1) ∧
      Input (cap σ) frame a b tmp root inv k n κ P tail s2 ∧ Matches s2 (view d) ∧
      ∃ticks2≤(longCommand.emit.size+2)*(3*P.length+3), AnswerOK k P T [] κ ∧
        let e:=run R η d ticks2
        e.pc=pc+longOffset+longCommand.emit.size ∧ e.input=tail ∧ e.output=c.output ∧
        (e.mem 58).toNat=1 ∧ (∀j,128≤j → (e.mem j).toNat=(c.mem j).toNat) ∧
        (∀j<ticks2,¬IsCompleted R (run R η d j)) ∧
        ∀j≤ticks2,(run R η d j).coinPos=d.coinPos ∧ usedCells (run R η d j)≤usedCells d+128
    refine ⟨?_,?_,?_,?_,?_,hpeak,?_,?_,?_⟩
    · exact hpcRoute
    · simpa [d,c1] using hbranchin
    · simpa [d,c1] using hbranchout
    · simpa [d,c1] using hmem
    · simpa [d,c1] using hnotdone
    · simpa [s2,d,c1] using input2
    · simpa [s2,d,c1] using matches2
    · refine ⟨ticks2,⟨hticks2,hanswer,?_⟩⟩
      change e.pc=pc+longOffset+longCommand.emit.size ∧ e.input=tail ∧ e.output=c.output ∧
        (e.mem 58).toNat=1 ∧ (∀j,128≤j → (e.mem j).toNat=(c.mem j).toNat) ∧
        (∀j<ticks2,¬IsCompleted R (run R η d j)) ∧
        ∀j≤ticks2,(run R η d j).coinPos=d.coinPos ∧ usedCells (run R η d j)≤usedCells d+128
      refine ⟨?_,?_,?_,?_,?_,?_,hpeak2⟩
      · simpa [e,d,longCommand,NativeBoundedFallbackDispatchCode.longCommand] using hepc
      · simpa [e,d] using hein
      · calc
          e.output=d.output := by simpa [e] using heout
          _=s.output := hbranchout
          _=c.output := start.output.symm
      · simpa [e,d] using hflag
      · intro j hj
        have outside : Outside 64 j := by simp [Outside]; omega
        calc
          (e.mem j).toNat=(d.mem j).toNat := by simpa [e] using hheap j hj
          _=(c1.mem j).toNat := congrArg BitVec.toNat (hmem j (by omega))
          _=cutState.mem j := hmatches.mem j outside
          _=s.mem j := hframe j (by omega)
          _=(c.mem j).toNat := (start.mem j outside).symm
      · simpa [e,d] using hnd
