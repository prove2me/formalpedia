-- Prove2me | Theorems.hex_0f.hex_ab.Thm_ChachaPolyCt_Inst_envOk_of_kept
-- name    : ChachaPolyCt.Inst.envOk_of_kept
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T10:50:16.431078+00:00
-- url     : https://prove2.me/theorems/0fab279d-3ef1-5c26-bc19-8317870dcb94
-- title:
--   The call environment survives a call that keeps it
-- statement:
--   If `EnvOk s` and `EnvKept s s'`, then `EnvOk s'`.
--
--   Part of the instance layer of the constant-time ChaCha20-Poly1305 mission (namespace `ChachaPolyCt.Inst`): facts about its executable, kernel and environment shared by proofs of its contracts.
-- source:
--   the constant-time ChaCha20-Poly1305 mission's contracts over its executable (bundles Def_ChachaPolyCt_Calls and the other ChachaPolyCt bundles, on bundle Def_Arm64v080Ct_Contract), Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a fact about the executable's image, its static data and its environment; ours

import Definitions.hex_24.hex_9d.Def_ChachaPolyCt_Calls

open Arm64 ChachaPolyCt

theorem ChachaPolyCt.Inst.envOk_of_kept {s s' : State} (h : EnvOk s) (hk : EnvKept s s') : EnvOk s' := by sorry
