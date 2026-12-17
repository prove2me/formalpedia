-- Prove2me | Theorems.hex_25.hex_c5.Thm_ChachaPolyCt_Inst_others_not_static
-- name    : ChachaPolyCt.Inst.others_not_static
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T10:52:12.842872+00:00
-- url     : https://prove2.me/theorems/25c53b3d-0c8a-5f71-97ee-f0d7ad80c61b
-- title:
--   Memory owned by other code is off the executable's static data
-- statement:
--   For every heap environment `env : HeapEnv` and every address `a` with `env.others a`, `a` is not in `HeapStatic`, `ErrStatic`, `DrvGlobals`, `InErrno`, `ExitStatics`, `FrozenStatic`, nor `InImage`.
--
--   Part of the instance layer of the constant-time ChaCha20-Poly1305 mission (namespace `ChachaPolyCt.Inst`): facts about its executable, kernel and environment shared by proofs of its contracts.
-- source:
--   the constant-time ChaCha20-Poly1305 mission's contracts over its executable (bundles Def_ChachaPolyCt_Calls and the other ChachaPolyCt bundles, on bundle Def_Arm64v080Ct_Contract), Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a fact about the executable's image, its static data and its environment; ours

import Definitions.hex_2c.hex_e3.Def_ChachaPolyCt_Driver

open Arm64 ChachaPolyCt

theorem ChachaPolyCt.Inst.others_not_static (env : HeapEnv) {a : BitVec 64} (h : env.others a) :
    ¬ HeapStatic a ∧ ¬ ErrStatic a ∧ ¬ DrvGlobals a ∧ ¬ InErrno a ∧ ¬ ExitStatics a ∧
      ¬ FrozenStatic a ∧ ¬ InImage a := by sorry
