-- Prove2me | Theorems.hex_00.hex_80.Thm_ChachaPolyCt_Inst_writableImage_image
-- name    : ChachaPolyCt.Inst.writableImage_image
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T10:48:44.108559+00:00
-- url     : https://prove2.me/theorems/0080bd22-2f74-5f6a-a10f-2d7d558d1d41
-- title:
--   The bytes of the writable segments lie in the executable's image
-- statement:
--   For every address `a`, if `InWritableImage a` then `InImage a` (the image is `[0x1000000, 0x1012000)`).
--
--   Part of the instance layer of the constant-time ChaCha20-Poly1305 mission (namespace `ChachaPolyCt.Inst`): facts about its executable, kernel and environment shared by proofs of its contracts.
-- source:
--   the constant-time ChaCha20-Poly1305 mission's contracts over its executable (bundles Def_ChachaPolyCt_Calls and the other ChachaPolyCt bundles, on bundle Def_Arm64v080Ct_Contract), Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a fact about the executable's image, its static data and its environment; ours

import Definitions.hex_24.hex_9d.Def_ChachaPolyCt_Calls

open Arm64 ChachaPolyCt

theorem ChachaPolyCt.Inst.writableImage_image {a : BitVec 64} (h : InWritableImage a) : InImage a := by sorry
