-- Prove2me | Theorems.hex_3f.hex_f5.Thm_ChachaPolyCt_Inst_kRet_mprotect
-- name    : ChachaPolyCt.Inst.kRet_mprotect
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T10:50:23.165404+00:00
-- url     : https://prove2.me/theorems/3ff5530d-4ab4-512c-811a-34249d7324af
-- title:
--   A running result of `mprotect` is a normal return
-- statement:
--   If `(execMprotect s).status = .Running`, then `KRet s (execMprotect s)`.
--
--   Part of the instance layer of the constant-time ChaCha20-Poly1305 mission (namespace `ChachaPolyCt.Inst`): facts about its executable, kernel and environment shared by proofs of its contracts.
-- source:
--   the constant-time ChaCha20-Poly1305 mission's contracts over its executable (bundles Def_ChachaPolyCt_Calls and the other ChachaPolyCt bundles, on bundle Def_Arm64v080Ct_Contract), Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a lemma about system calls under a deterministic kernel; ours

import Definitions.hex_49.hex_cd.Def_Arm64v080Ct_Contract
import Definitions.hex_71.hex_55.Def_ChachaPolyCt_Inst

open Arm64 Arm64Ct ChachaPolyCt.Inst

theorem ChachaPolyCt.Inst.kRet_mprotect (s : State) (hr : (execMprotect s).status = .Running) :
    KRet s (execMprotect s) := by sorry
