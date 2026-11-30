-- Prove2me | solution 1 for AesGcmKenc.one_pure
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-29T20:37:56.412135+00:00
-- url     : https://prove2.me/submissions/15c0a0ec-daa6-480a-9321-d862bfc9db15

import Mathlib.Tactic.IntervalCases
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Definitions.hex_2b.hex_a8.Def_Arm64_ISA_Semantics
import Definitions.hex_85.hex_fb.Def_Ke128B000

section
-- module Solutions.AesGcmKencC128.Kenc_Run
/-! # A block executor

`eff i s` is the effect of the instruction `i` when its memory accesses are permitted (`Ok i s`).
`chain` runs a list of instructions by evaluation. -/

set_option autoImplicit false

namespace AesGcmKenc

open Arm64 Arm64.Obj AesGcmFw AesGcmDebian

/-! ## `Good` per instruction shape -/


/-! ## Permissions survive stores -/

/-! ## Blocks with base registers

A block's memory accesses are addressed from base registers (or `sp`) that change only by the
post-increments of the accesses themselves. `Sim` collects the accesses relative to the entry
state. -/

/-- A pure instruction keeps memory, `sp` and the base registers. -/
theorem one_pure_oai {B : List (BitVec 5)} {i : Instr} {d : BitVec 5 → Nat}
    (hok : ∀ s : State, Ok i s)
    (h : ∀ s : State, (eff i s).sp = s.sp ∧ (eff i s).mem = s.mem)
    (hr : ∀ s : State, ∀ n ∈ B, (eff i s).regs.regs n = s.regs.regs n) : One B i d d [] := by
  intro s0 s r _
  refine ⟨hok s, ⟨fun n hn => by rw [hr s n hn]; exact r.regs n hn, ?_, ?_, ?_⟩⟩
  · rw [(h s).1]; exact r.sp
  · have := r.al; unfold State.spAligned at this ⊢; rw [(h s).1]; exact this
  · rw [(h s).2]; exact r.mono

end AesGcmKenc
end

theorem solution : type_of% @AesGcmKenc.one_pure_oai := @AesGcmKenc.one_pure_oai
