-- Prove2me | solution 1 for Q783.Ctx.facts_q809l
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-13T20:38:35.357793+00:00
-- url     : https://prove2.me/submissions/69b8b404-4912-4c1e-815d-fe3e9d2094da

import Std.Tactic.BVDecide
import Definitions.hex_58.hex_55.Def_ChachaPolyBoringssl_XChacha
import Definitions.hex_84.hex_87.Def_ChachaPolyCt_Leaf
import Definitions.hex_ca.hex_f1.Def_Q809L000

section
-- module Solutions.Q809L.Q783.ChWrapInv
/-!
# q783: the invariant of `CRYPTO_chacha_20`'s frame between instructions and calls

`sp0` is the entry stack pointer, the frame is `[sp0 - 0x70, sp0)`: the key copy at `sp0 - 0x70`
(32 bytes), the counter block at `sp0 - 0x50` (16 bytes: the counter word, then the nonce copy at
`sp0 - 0x4c`), the saved registers at `sp0 - 0x40` (x29, x30, x24, x23, x22, x21, x20, x19).
-/

open Arm64 ChachaPolyCt ChachaPolyBoringssl Q772

set_option maxRecDepth 100000

namespace Q783

variable (p : PlainArgs ChArgs) (sp0 : BitVec 64)

theorem Ctx.facts_q809l_oai {E : Bool → State} {ra : BitVec 64} (h : Ctx p sp0 E ra) : Facts p sp0 E := by
  have P := h.pre false
  obtain ⟨_, _, _, _, hsec, hsec30, hbd, hrd, hrw, hns, hgot, hneed, h48, _⟩ := P
  have mi : ∀ x ∈ (chShape p).ins, x ∈ (chShape p).ins ++ (chShape p).outs :=
    fun x hx => List.mem_append_left _ hx
  have mo : ∀ x ∈ (chShape p).outs, x ∈ (chShape p).ins ++ (chShape p).outs :=
    fun x hx => List.mem_append_right _ hx
  have i1 : (p.arg.inp, p.arg.n) ∈ (chShape p).ins := by simp [chShape]
  have i2 : (p.arg.key, 32) ∈ (chShape p).ins := by simp [chShape]
  have i3 : (p.arg.nonce, 12) ∈ (chShape p).ins := by simp [chShape]
  have o1 : (p.arg.out, p.arg.n) ∈ (chShape p).outs := by simp [chShape]
  have hsp : (E false).sp = sp0 := h.sp false
  have args : ∀ b, (E b).regs.read 0 = p.arg.out ∧ (E b).regs.read 1 = p.arg.inp ∧
      (E b).regs.read 2 = len64 p.arg.n ∧ (E b).regs.read 3 = p.arg.key ∧
      (E b).regs.read 4 = p.arg.nonce := by
    intro b
    have ha := (h.pre b).1.1
    exact ⟨ha 0 (by simp [chShape]) (by omega), ha 1 (by simp [chShape]) (by omega),
      ha 2 (by simp [chShape]) (by omega), ha 3 (by simp [chShape]) (by omega),
      ha 4 (by simp [chShape]) (by omega)⟩
  refine ⟨(hbd _ (mo _ o1)).1, (hbd _ (mo _ o1)).2, (hbd _ (mi _ i1)).2, (hbd _ (mi _ i2)).2,
    ?_, ?_, ?_, ?_, fun b => (h.pre b).2.2.2.2.2.2.2.1 _ i1, fun b => (h.pre b).2.2.2.2.2.2.2.1 _ i2,
    fun b => (h.pre b).2.2.2.2.2.2.2.1 _ i3, fun b => (h.pre b).2.2.2.2.2.2.2.2.1 _ o1,
    hgot _ o1, ?_, ?_, fun b => (args b).1, fun b => (args b).2.1, fun b => (args b).2.2.1,
    fun b => (args b).2.2.2.1, fun b => (args b).2.2.2.2, hsec, hsec30⟩
  · have : p.stackLo.toNat + 2048 ≤ (E false).sp.toNat := hneed
    rw [hsp] at this; exact this
  · intro a ha; have := hns _ (mo _ o1) a ha; rw [hsp] at this; exact this
  · intro a ha; have := hns _ (mi _ i1) a ha; rw [hsp] at this; exact this
  · intro a ha; have := hns _ (mi _ i2) a ha; rw [hsp] at this; exact this
  · intro b a ha
    have := (h.pre b).2.2.2.2.2.2.2.2.2.2.2.2.2 a
    rw [h.sp b] at this; exact this ha
  · rw [hsp] at h48; exact h48

end Q783
end

theorem solution : type_of% @Q783.Ctx.facts_q809l_oai := @Q783.Ctx.facts_q809l_oai
