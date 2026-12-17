-- Prove2me | Theorems.hex_18.hex_61.Thm_ChachaPolyCt_Inst_libc_image
-- name    : ChachaPolyCt.Inst.libc_image
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T10:51:01.950934+00:00
-- url     : https://prove2.me/theorems/1861d56e-31f2-5ed0-ab4e-66f8127a6108
-- title:
--   musl's `libc` structure lies in the executable's image
-- statement:
--   For every address `a` among the `0x68` bytes from `libcAddr` (`InRange libcAddr 0x68 a`), `InImage a`.
--
--   Part of the instance layer of the constant-time ChaCha20-Poly1305 mission (namespace `ChachaPolyCt.Inst`): facts about its executable, kernel and environment shared by proofs of its contracts.
-- source:
--   the constant-time ChaCha20-Poly1305 mission's contracts over its executable (bundles Def_ChachaPolyCt_Calls and the other ChachaPolyCt bundles, on bundle Def_Arm64v080Ct_Contract), Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a fact about the executable's image, its static data and its environment; ours

import Definitions.hex_24.hex_9d.Def_ChachaPolyCt_Calls

open Arm64 ChachaPolyCt

theorem ChachaPolyCt.Inst.libc_image {a : BitVec 64} (h : InRange libcAddr 0x68 a) : InImage a := by sorry
