-- Prove2me | Theorems.hex_11.hex_f5.Thm_ChachaPolyCt_Inst_heapStatic_not_frozenStatic
-- name    : ChachaPolyCt.Inst.heapStatic_not_frozenStatic
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T10:46:32.816351+00:00
-- url     : https://prove2.me/theorems/11f5fac1-add1-5b40-b9af-f1ba88feb57f
-- title:
--   The allocator's static data is not frozen
-- statement:
--   For every address `a`, if `HeapStatic a` then `¬ FrozenStatic a`.
--
--   Part of the instance layer of the constant-time ChaCha20-Poly1305 mission (namespace `ChachaPolyCt.Inst`): facts about its executable, kernel and environment shared by proofs of its contracts.
-- source:
--   the constant-time ChaCha20-Poly1305 mission's contracts over its executable (bundles Def_ChachaPolyCt_Calls and the other ChachaPolyCt bundles, on bundle Def_Arm64v080Ct_Contract), Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a fact about the executable's image, its static data and its environment; ours

import Definitions.hex_b8.hex_ab.Def_ChachaPolyCt_Heap

open Arm64 ChachaPolyCt

theorem ChachaPolyCt.Inst.heapStatic_not_frozenStatic {a : BitVec 64} (h : HeapStatic a) : ¬ FrozenStatic a := by sorry
