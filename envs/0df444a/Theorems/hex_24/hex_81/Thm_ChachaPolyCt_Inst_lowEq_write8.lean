-- Prove2me | Theorems.hex_24.hex_81.Thm_ChachaPolyCt_Inst_lowEq_write8
-- name    : ChachaPolyCt.Inst.lowEq_write8
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T10:50:29.331253+00:00
-- url     : https://prove2.me/theorems/24811b4e-5f7d-5b1a-89b8-6f33d013c74e
-- title:
--   Writing the same byte to both states keeps low equivalence
-- statement:
--   If `LowEq S s₁ s₂` and the address `a` is `IsRw` in both memories, then for every byte `x`, `LowEq S { s₁ with mem := s₁.mem.write8 a x } { s₂ with mem := s₂.mem.write8 a x }`.
--
--   Part of the instance layer of the constant-time ChaCha20-Poly1305 mission (namespace `ChachaPolyCt.Inst`): facts about its executable, kernel and environment shared by proofs of its contracts.
-- source:
--   the constant-time ChaCha20-Poly1305 mission's contracts over its executable (bundles Def_ChachaPolyCt_Calls and the other ChachaPolyCt bundles, on bundle Def_Arm64v080Ct_Contract), Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a lemma about lockstep execution, nesting and low equivalence; ours

import Definitions.hex_49.hex_cd.Def_Arm64v080Ct_Contract

open Arm64 Arm64Ct

theorem ChachaPolyCt.Inst.lowEq_write8 {S : Secrets} {s₁ s₂ : State} (h : Arm64Ct.LowEq S s₁ s₂)
    (a : BitVec 64) (x : BitVec 8) (h1 : IsRw s₁.mem a) (h2 : IsRw s₂.mem a) :
    Arm64Ct.LowEq S { s₁ with mem := s₁.mem.write8 a x } { s₂ with mem := s₂.mem.write8 a x } := by sorry
