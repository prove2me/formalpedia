-- Prove2me | Theorems.hex_3f.hex_e3.Thm_ChachaPolyCt_Inst_brk_eq
-- name    : ChachaPolyCt.Inst.brk_eq
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T10:49:34.191108+00:00
-- url     : https://prove2.me/theorems/3fe3efbd-3a0e-5166-9d33-d71af4561d69
-- title:
--   `brk` gives the same result on states with the same placement view and program break
-- statement:
--   If `PlacementView s₁ s₂`, `s₁.os.brk = s₂.os.brk` and `s₁.os.brkStart = s₂.os.brkStart`, then `execBrk s₁` and `execBrk s₂` have the same `x0` and the same status.
--
--   Part of the instance layer of the constant-time ChaCha20-Poly1305 mission (namespace `ChachaPolyCt.Inst`): facts about its executable, kernel and environment shared by proofs of its contracts.
-- source:
--   the constant-time ChaCha20-Poly1305 mission's contracts over its executable (bundles Def_ChachaPolyCt_Calls and the other ChachaPolyCt bundles, on bundle Def_Arm64v080Ct_Contract), Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a lemma about system calls under a deterministic kernel; ours

import Definitions.hex_49.hex_cd.Def_Arm64v080Ct_Contract

open Arm64 Arm64Ct

theorem ChachaPolyCt.Inst.brk_eq {s₁ s₂ : State} (h : Arm64Ct.PlacementView s₁ s₂) (hb : s₁.os.brk = s₂.os.brk)
    (hbs : s₁.os.brkStart = s₂.os.brkStart) :
    (execBrk s₁).regs.read 0 = (execBrk s₂).regs.read 0 ∧
      (execBrk s₁).status = (execBrk s₂).status := by sorry
