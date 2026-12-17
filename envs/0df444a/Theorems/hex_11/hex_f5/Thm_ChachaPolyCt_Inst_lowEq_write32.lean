-- Prove2me | Theorems.hex_11.hex_f5.Thm_ChachaPolyCt_Inst_lowEq_write32
-- name    : ChachaPolyCt.Inst.lowEq_write32
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T10:52:04.674771+00:00
-- url     : https://prove2.me/theorems/11f560ba-3741-5951-af1e-517f1551418a
-- title:
--   Writing the same 32-bit word to both states keeps low equivalence
-- statement:
--   If `LowEq S s₁ s₂` and the 4 bytes from `a` are readable-writable in both memories (`RwN _ a 4`), then for every 32-bit `x`, `LowEq S { s₁ with mem := s₁.mem.write32 a x } { s₂ with mem := s₂.mem.write32 a x }`.
--
--   Part of the instance layer of the constant-time ChaCha20-Poly1305 mission (namespace `ChachaPolyCt.Inst`): facts about its executable, kernel and environment shared by proofs of its contracts.
-- source:
--   the constant-time ChaCha20-Poly1305 mission's contracts over its executable (bundles Def_ChachaPolyCt_Calls and the other ChachaPolyCt bundles, on bundle Def_Arm64v080Ct_Contract), Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a lemma about lockstep execution, nesting and low equivalence; ours

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib

open Arm64 Arm64Ct

theorem ChachaPolyCt.Inst.lowEq_write32 {S : Secrets} {s₁ s₂ : State} (h : Arm64Ct.LowEq S s₁ s₂)
    (a : BitVec 64) (x : BitVec 32) (h1 : Arm64Ct.RwN s₁.mem a 4) (h2 : Arm64Ct.RwN s₂.mem a 4) :
    Arm64Ct.LowEq S { s₁ with mem := s₁.mem.write32 a x } { s₂ with mem := s₂.mem.write32 a x } := by sorry
