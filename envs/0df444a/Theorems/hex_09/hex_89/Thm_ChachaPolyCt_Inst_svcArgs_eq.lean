-- Prove2me | Theorems.hex_09.hex_89.Thm_ChachaPolyCt_Inst_svcArgs_eq
-- name    : ChachaPolyCt.Inst.svcArgs_eq
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T10:49:06.771537+00:00
-- url     : https://prove2.me/theorems/0989c300-68da-5007-9f0e-ebc315a97602
-- title:
--   Two register-only system calls with the same arguments and result record the same event
-- statement:
--   For every `nr`: if `ArgEq s₁ s₂` and `s₁'.regs.read 0 = s₂'.regs.read 0`, then `svcArgs s₁ s₁' nr = svcArgs s₂ s₂' nr`.
--
--   Part of the instance layer of the constant-time ChaCha20-Poly1305 mission (namespace `ChachaPolyCt.Inst`): facts about its executable, kernel and environment shared by proofs of its contracts.
-- source:
--   the constant-time ChaCha20-Poly1305 mission's contracts over its executable (bundles Def_ChachaPolyCt_Calls and the other ChachaPolyCt bundles, on bundle Def_Arm64v080Ct_Contract), Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a lemma about system calls under a deterministic kernel; ours

import Definitions.hex_49.hex_cd.Def_Arm64v080Ct_Contract
import Definitions.hex_71.hex_55.Def_ChachaPolyCt_Inst

open Arm64 Arm64Ct ChachaPolyCt.Inst

theorem ChachaPolyCt.Inst.svcArgs_eq {s₁ s₂ s₁' s₂' : State} (nr : BitVec 64) (ha : ArgEq s₁ s₂)
    (hr : s₁'.regs.read 0 = s₂'.regs.read 0) : svcArgs s₁ s₁' nr = svcArgs s₂ s₂' nr := by sorry
