-- Prove2me | Theorems.hex_30.hex_3b.Thm_ChachaPolyCt_Inst_step_of_sp_lt
-- name    : ChachaPolyCt.Inst.step_of_sp_lt
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T10:49:10.132189+00:00
-- url     : https://prove2.me/theorems/303b3f76-c14c-5024-8cb4-8113e5effbed
-- title:
--   One lockstep instruction step of the executable strictly inside a nested call
-- statement:
--   For a deterministic kernel `k`, pairs `s` (the call entries), `S`, `T` and a postcondition `Q`: let the word at offset `o` of the executable's code (`codeWord scriptElfAt o`, with `o` a multiple of 4 and `o + 4 ≤ 0xe000`) decode to an instruction `i` other than `svc #0`, at an address `0x1001000 + o` outside `InMain`. If both `S b` hold the code and are running with `PSTATE.DIT` set (`GoodAt 0x1001000 scriptElfAt 0xe000 S`), are at that address, have stack pointers strictly below those of `s b`, `execInstPure i (S b) = T b`, the instruction's effects from each are the same clean list `eff`, and `TReach (kernelProgram k) (fun b => NStop InMain (s b)) T Q`, then `TReach (kernelProgram k) (fun b => NStop InMain (s b)) S Q`. No hypothesis on the return addresses `x30` is needed.
--
--   Part of the instance layer of the constant-time ChaCha20-Poly1305 mission (namespace `ChachaPolyCt.Inst`): facts about its executable, kernel and environment shared by proofs of its contracts.
-- source:
--   the constant-time ChaCha20-Poly1305 mission's contracts over its executable (bundles Def_ChachaPolyCt_Calls and the other ChachaPolyCt bundles, on bundle Def_Arm64v080Ct_Contract), Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a lemma about lockstep execution, nesting and low equivalence; ours

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_24.hex_9d.Def_ChachaPolyCt_Calls

open Arm64 ChachaPolyCt

theorem ChachaPolyCt.Inst.step_of_sp_lt {k : State → State} {s S T : Bool → State} {Q : (Bool → State) → Prop}
    (o : Nat) (i : Instr) (eff : List Effect)
    (hdec : decode (Arm64Ct.codeWord scriptElfAt o) = some i) (ho : o + 4 ≤ 0xe000)
    (h4 : o % 4 = 0) (hi : i ≠ .system false 0#16)
    (hm : ¬ InMain (0x1001000#64 + BitVec.ofNat 64 o))
    (hg : Arm64Ct.GoodAt 0x1001000#64 scriptElfAt 0xe000 S)
    (hpc : ∀ b, (S b).pc = 0x1001000#64 + BitVec.ofNat 64 o)
    (hsp : ∀ b, (S b).sp.toNat < (s b).sp.toNat)
    (hx : ∀ b, execInstPure i (S b) = T b)
    (he : ∀ b, instEffects (S b) (T b) i = eff) (hc : Arm64Ct.Clean eff)
    (h : Arm64Ct.TReach (kernelProgram k) (fun b => Arm64Ct.NStop InMain (s b)) T Q) :
    Arm64Ct.TReach (kernelProgram k) (fun b => Arm64Ct.NStop InMain (s b)) S Q := by sorry
