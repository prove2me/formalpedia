-- Prove2me | Theorems.hex_23.hex_7a.Thm_ChachaPolyCt_Inst_kRet_munmap
-- name    : ChachaPolyCt.Inst.kRet_munmap
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T10:49:08.296655+00:00
-- url     : https://prove2.me/theorems/237a54ac-3772-5a20-9f63-6285c3e71ba3
-- title:
--   A running result of `munmap` is a normal return
-- statement:
--   If `(execMunmap s).status = .Running`, then `KRet s (execMunmap s)`.
--
--   Part of the instance layer of the constant-time ChaCha20-Poly1305 mission (namespace `ChachaPolyCt.Inst`): facts about its executable, kernel and environment shared by proofs of its contracts.
-- source:
--   the constant-time ChaCha20-Poly1305 mission's contracts over its executable (bundles Def_ChachaPolyCt_Calls and the other ChachaPolyCt bundles, on bundle Def_Arm64v080Ct_Contract), Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a lemma about system calls under a deterministic kernel; ours

import Definitions.hex_49.hex_cd.Def_Arm64v080Ct_Contract
import Definitions.hex_71.hex_55.Def_ChachaPolyCt_Inst

open Arm64 Arm64Ct ChachaPolyCt.Inst

theorem ChachaPolyCt.Inst.kRet_munmap (s : State) (hr : (execMunmap s).status = .Running) :
    KRet s (execMunmap s) := by sorry
