-- Prove2me | Theorems.hex_40.hex_3e.Thm_ChachaPolyCt_Inst_exitBytes_image
-- name    : ChachaPolyCt.Inst.exitBytes_image
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T10:48:40.402369+00:00
-- url     : https://prove2.me/theorems/403e26ee-d275-5b22-9f88-312ee4b78176
-- title:
--   The bytes of the exit path's bytes lie in the executable's image
-- statement:
--   For every address `a`, if `ExitBytes a` then `InImage a` (the image is `[0x1000000, 0x1012000)`).
--
--   Part of the instance layer of the constant-time ChaCha20-Poly1305 mission (namespace `ChachaPolyCt.Inst`): facts about its executable, kernel and environment shared by proofs of its contracts.
-- source:
--   the constant-time ChaCha20-Poly1305 mission's contracts over its executable (bundles Def_ChachaPolyCt_Calls and the other ChachaPolyCt bundles, on bundle Def_Arm64v080Ct_Contract), Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a fact about the executable's image, its static data and its environment; ours

import Definitions.hex_2c.hex_e3.Def_ChachaPolyCt_Driver

open Arm64 ChachaPolyCt

theorem ChachaPolyCt.Inst.exitBytes_image {a : BitVec 64} (h : ExitBytes a) : InImage a := by sorry
