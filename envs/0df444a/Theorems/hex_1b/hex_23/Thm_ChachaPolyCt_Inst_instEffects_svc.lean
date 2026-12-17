-- Prove2me | Theorems.hex_1b.hex_23.Thm_ChachaPolyCt_Inst_instEffects_svc
-- name    : ChachaPolyCt.Inst.instEffects_svc
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T10:51:38.579575+00:00
-- url     : https://prove2.me/theorems/1b23b59e-0cc3-5e0e-a99e-90f7e178dc6e
-- title:
--   The effects of `svc #0` are those of the Linux system-call model
-- statement:
--   For all states `s`, `s'`, `instEffects s s' (.system false 0#16) = linuxSvcEffects s s'`.
--
--   Part of the instance layer of the constant-time ChaCha20-Poly1305 mission (namespace `ChachaPolyCt.Inst`): facts about its executable, kernel and environment shared by proofs of its contracts.
-- source:
--   the constant-time ChaCha20-Poly1305 mission's contracts over its executable (bundles Def_ChachaPolyCt_Calls and the other ChachaPolyCt bundles, on bundle Def_Arm64v080Ct_Contract), Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a lemma about system calls under a deterministic kernel; ours

import Definitions.hex_49.hex_cd.Def_Arm64v080Ct_Contract

open Arm64 Arm64Ct

theorem ChachaPolyCt.Inst.instEffects_svc (s s' : State) :
    instEffects s s' (.system false 0#16) = linuxSvcEffects s s' := by sorry
