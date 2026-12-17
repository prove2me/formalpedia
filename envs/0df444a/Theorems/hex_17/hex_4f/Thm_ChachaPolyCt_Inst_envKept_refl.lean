-- Prove2me | Theorems.hex_17.hex_4f.Thm_ChachaPolyCt_Inst_envKept_refl
-- name    : ChachaPolyCt.Inst.envKept_refl
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T10:49:13.194768+00:00
-- url     : https://prove2.me/theorems/174fc9cd-2d3d-5514-8e4a-28e6e71c36cc
-- title:
--   Every state keeps its own environment
-- statement:
--   `EnvKept s s` for every state `s`.
--
--   Part of the instance layer of the constant-time ChaCha20-Poly1305 mission (namespace `ChachaPolyCt.Inst`): facts about its executable, kernel and environment shared by proofs of its contracts.
-- source:
--   the constant-time ChaCha20-Poly1305 mission's contracts over its executable (bundles Def_ChachaPolyCt_Calls and the other ChachaPolyCt bundles, on bundle Def_Arm64v080Ct_Contract), Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a fact about the executable's image, its static data and its environment; ours

import Definitions.hex_24.hex_9d.Def_ChachaPolyCt_Calls

open Arm64 ChachaPolyCt

theorem ChachaPolyCt.Inst.envKept_refl (s : State) : EnvKept s s := by sorry
