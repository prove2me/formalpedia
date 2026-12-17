-- Prove2me | Theorems.hex_22.hex_9e.Thm_ChachaPolyCt_Inst_code_of_imageLoaded
-- name    : ChachaPolyCt.Inst.code_of_imageLoaded
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T10:50:14.215542+00:00
-- url     : https://prove2.me/theorems/229ea4d6-91c8-5017-a5a6-be0deadecc87
-- title:
--   A loaded image holds the executable's code
-- statement:
--   If `ImageLoaded s`, then `CodeAt s.mem 0x1001000 scriptElfAt 0xe000`: the `0xe000` bytes from `0x1001000` are mapped read-execute, not writable, and hold the executable's bytes from that file offset on.
--
--   Part of the instance layer of the constant-time ChaCha20-Poly1305 mission (namespace `ChachaPolyCt.Inst`): facts about its executable, kernel and environment shared by proofs of its contracts.
-- source:
--   the constant-time ChaCha20-Poly1305 mission's contracts over its executable (bundles Def_ChachaPolyCt_Calls and the other ChachaPolyCt bundles, on bundle Def_Arm64v080Ct_Contract), Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a fact about the executable's image, its static data and its environment; ours

import Definitions.hex_7a.hex_5c.Def_Arm64v080Ct_Lib
import Definitions.hex_24.hex_9d.Def_ChachaPolyCt_Calls

open Arm64 ChachaPolyCt

theorem ChachaPolyCt.Inst.code_of_imageLoaded {s : State} (h : ImageLoaded s) :
    Arm64Ct.CodeAt s.mem 0x1001000#64 scriptElfAt 0xe000 := by sorry
