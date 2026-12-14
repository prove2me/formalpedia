-- Prove2me | solution 1 for DynApproxIdx.Main.native_bounded_fallback_dispatch_short_entry_safe
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T22:50:52.186258+00:00
-- url     : https://prove2.me/submissions/2ea2ad1e-2c85-4e4c-bc4c-dd78e1e86025

import Definitions.hex_95.hex_b7.Def_DynApproxIdx_Main_NativeBoundedFallbackDispatchShortEntrySafe
import Theorems.hex_cf.hex_08.Thm_DynApproxIdx_Main_native_query_pattern_cutoff
import Theorems.hex_22.hex_ef.Thm_DynApproxIdx_Main_native_command_link
import Theorems.hex_19.hex_7a.Thm_DynApproxIdx_Main_native_bounded_fallback_dispatch_branch

open DynApproxIdx.Main
open DynApproxIdx.Main.NativeBoundedFallbackDispatchShortEntrySafe
open DynApproxIdx.Main.NativeBoundedFallbackDispatchCode
open DynApproxIdx.Main.NativeBoundedFallbackQueryInput (Input cutoff)
open DynApproxIdx.Main.NativeBoundedFallbackQueryRAMSafe (Input)
open DynApproxIdx.Main.RangeTree.RAM
open DynBrooks

private theorem lengthCode (b : Block) (pc : ℕ) : (b.code pc).length=b.size := by
  induction b generalizing pc <;> simp [Block.code,Block.size, *] <;> omega

private theorem leftAt {R : Program} {pc : ℕ} {a b : Program}
    (h : At R pc (a++b)) : At R pc a := by
  intro i hi
  have h' := h i (by simp; omega)
  simpa [List.getElem?_append_left hi] using h'

theorem solution : NativeBoundedFallbackDispatchShortEntrySafe.Spec := by
  intro σ bits frame B top root inv a b tmp k x names P T tail κ s input nEq short cutoffInput lengthInput wide hx hy R η pc commit c pcEq whole start
  obtain ⟨q,hBE,hseven,hinput,houtput,hframe⟩ :=
    native_query_pattern_cutoff.1 (cap σ) T.length k κ s cutoffInput
  let pre := NativeQueryPatternCutoff.program.emit.code pc
  have hpreLen : pre.length=NativeQueryPatternCutoff.program.emit.size := lengthCode _ _
  have preAt : At R pc pre := by
    have whole' : At R pc (pre ++ (NativeBranchBoundedUnsigned.code 8 7 0
        (longPc pc) (shortPc frame pc) ++
        (longCommand.emit.code (longPc pc) ++ [.jmp commit] ++
          (shortCommand frame).emit.code (shortPc frame pc) ++ [.jmp commit]))) := by
      simpa [NativeBoundedFallbackDispatchCode.code,pre] using whole
    exact leftAt whole'
  have room : NativeQueryPatternCutoff.program.room := native_query_pattern_cutoff.2
  obtain ⟨t,tbound,pcEnd,matchesQ,early,peak⟩ := native_command_link
    NativeQueryPatternCutoff.program room σ bits wide s q 2 hBE R η pc c pcEq preAt start
  let c1:=run R η c t
  have c1pc : c1.pc=pc+NativeQueryPatternCutoff.program.emit.size := by simpa [c1] using pcEnd
  have reg7 : (c1.mem 7).toNat=cutoff κ T.length k := by
    calc (c1.mem 7).toNat=q.mem 7 := matchesQ.mem 7 (Or.inl (by decide))
      _=cutoff κ T.length k := hseven
  have reg0 : (c1.mem 0).toNat=P.length := by
    calc (c1.mem 0).toNat=q.mem 0 := matchesQ.mem 0 (Or.inl (by decide))
      _=s.mem 0 := hframe 0 (by decide)
      _=P.length := lengthInput
  have branch := native_bounded_fallback_dispatch_branch frame pc commit bits R η c1
    (cutoff κ T.length k) P.length c1pc whole reg7 reg0 hx hy
  have notLong : ¬cutoff κ T.length k<P.length := Nat.not_lt_of_ge short
  have branch' := by simpa [notLong,NativeBranchBoundedUnsigned.target] using branch
  rcases branch' with ⟨pcD,memD,inputD,outputD,alive,branchPeak⟩
  let d := run R η c1 (NativeBranchBoundedUnsigned.ticks (cutoff κ T.length k) P.length)
  let s2 : NatState := ⟨fun j=>(d.mem j).toNat,d.input,d.output⟩
  have inEq : d.input=s.input := by
    calc
      d.input=c1.input := inputD
      _=q.input := matchesQ.input
      _=s.input := hinput
  have outEq : d.output=s.output := by
    calc
      d.output=c1.output := outputD
      _=q.output := matchesQ.output
      _=s.output := houtput
  have kept : ∀j,(128≤j ∨ j≤6) → s2.mem j=s.mem j := by
    intro j hj
    have j7 : j≠7 := by omega
    have j8 : j≠8 := by omega
    have outside : Outside 64 j := by simp [Outside]; omega
    dsimp [s2]
    change (d.mem j).toNat=s.mem j
    calc
      (d.mem j).toNat=(c1.mem j).toNat := by rw [memD j j8]
      _=q.mem j := matchesQ.mem j outside
      _=s.mem j := hframe j j7
  refine ⟨q,t,hBE,hseven,hframe,tbound,?_,?_,?_⟩
  · exact c1pc
  · exact matchesQ
  · refine ⟨pcD,inEq,outEq,memD,alive,branchPeak,?_,?_⟩
    · change NativeBoundedFallbackQueryRAMSafe.Input (cap σ) frame B top root inv a b tmp k x names P T tail κ s2
      refine ⟨?_,?_⟩
      change DynApproxIdx.Main.NativeBoundedFallbackQueryInput.Input (cap σ) frame a b tmp root inv k T.length κ P tail s2
      refine ⟨input.read.frameBounds,input.read.bufferBase,input.read.boundedBuffer,?_,?_,input.read.values,?_,input.read.letters,input.read.sizeBound⟩
      · change ∀i<[a,b,tmp,root,inv].length,s2.mem (frame+i)=[a,b,tmp,root,inv][i]!
        intro i hi
        have hframeLow : 128≤frame := input.read.frameBounds.1
        rw [kept (frame+i) (Or.inl (by omega))]
        exact input.read.config i hi
      · refine ⟨?_,?_,?_,?_⟩
        · calc
            s2.mem 0=s.mem 0 := kept 0 (Or.inr (by omega))
            _=P.length := lengthInput
        · calc
            s2.mem 4=s.mem 4 := kept 4 (Or.inr (by omega))
            _=2+κ.code := input.read.encoded.2.1
        · calc
            s2.mem 5=s.mem 5 := kept 5 (Or.inr (by omega))
            _=T.length := input.read.encoded.2.2.1
        · calc
            s2.mem 6=s.mem 6 := kept 6 (Or.inr (by omega))
            _=k := input.read.encoded.2.2.2
      · change d.input=P++tail
        calc
          d.input=s.input := inEq
          _=P++tail := input.read.dataIn
      · intro u args d16 d17 d37 d40 d48 d31 words highFrame
        have highFrameToEntry : ∀j,128≤j → (j<a ∨ a+P.length≤j) → u.mem j=s.mem j := by
          intro j hj hout
          calc
            u.mem j=s2.mem j := highFrame j hj hout
            _=s.mem j := kept j (Or.inl hj)
        exact input.snapshot u args d16 d17 d37 d40 d48 d31 words highFrameToEntry
    · change Matches s2 (view d)
      exact ⟨by intro j hj; rfl,rfl,rfl⟩
