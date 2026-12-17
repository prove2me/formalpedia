-- Prove2me | Theorems.hex_20.hex_74.Thm_ChachaPolyCt_Inst_kRet_brk
-- name    : ChachaPolyCt.Inst.kRet_brk
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T10:49:08.297474+00:00
-- url     : https://prove2.me/theorems/2074f800-e148-57be-a5c3-64c7ef699ec3
-- title:
--   A running result of `brk` is a normal return
-- statement:
--   If `(execBrk s).status = .Running`, then `KRet s (execBrk s)`.
--
--   Part of the instance layer of the constant-time ChaCha20-Poly1305 mission (namespace `ChachaPolyCt.Inst`): facts about its executable, kernel and environment shared by proofs of its contracts.
-- source:
--   the constant-time ChaCha20-Poly1305 mission's contracts over its executable (bundles Def_ChachaPolyCt_Calls and the other ChachaPolyCt bundles, on bundle Def_Arm64v080Ct_Contract), Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a lemma about system calls under a deterministic kernel; ours

import Definitions.hex_49.hex_cd.Def_Arm64v080Ct_Contract
import Definitions.hex_71.hex_55.Def_ChachaPolyCt_Inst

open Arm64 Arm64Ct ChachaPolyCt.Inst

theorem ChachaPolyCt.Inst.kRet_brk (s : State) (hr : (execBrk s).status = .Running) : KRet s (execBrk s) := by sorry
