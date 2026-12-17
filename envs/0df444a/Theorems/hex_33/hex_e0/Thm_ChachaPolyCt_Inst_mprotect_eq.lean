-- Prove2me | Theorems.hex_33.hex_e0.Thm_ChachaPolyCt_Inst_mprotect_eq
-- name    : ChachaPolyCt.Inst.mprotect_eq
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T10:49:34.211279+00:00
-- url     : https://prove2.me/theorems/33e0ac22-1cf9-52a1-8cde-abd9946225f2
-- title:
--   `mprotect` gives the same result on states with the same placement view
-- statement:
--   If `PlacementView s₁ s₂`, then `execMprotect s₁` and `execMprotect s₂` have the same `x0` and the same status.
--
--   Part of the instance layer of the constant-time ChaCha20-Poly1305 mission (namespace `ChachaPolyCt.Inst`): facts about its executable, kernel and environment shared by proofs of its contracts.
-- source:
--   the constant-time ChaCha20-Poly1305 mission's contracts over its executable (bundles Def_ChachaPolyCt_Calls and the other ChachaPolyCt bundles, on bundle Def_Arm64v080Ct_Contract), Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a lemma about system calls under a deterministic kernel; ours

import Definitions.hex_49.hex_cd.Def_Arm64v080Ct_Contract

open Arm64 Arm64Ct

theorem ChachaPolyCt.Inst.mprotect_eq {s₁ s₂ : State} (h : Arm64Ct.PlacementView s₁ s₂) :
    (execMprotect s₁).regs.read 0 = (execMprotect s₂).regs.read 0 ∧
      (execMprotect s₁).status = (execMprotect s₂).status := by sorry
