-- Prove2me | Theorems.hex_43.hex_0a.Thm_ChachaPolyCt_Inst_frozen_inImage
-- name    : ChachaPolyCt.Inst.frozen_inImage
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T10:49:42.611478+00:00
-- url     : https://prove2.me/theorems/430a4d90-5197-54e6-9fa6-fe04cbd90b91
-- title:
--   Frozen segments of the executable lie in its image
-- statement:
--   For every segment `r` of `scriptImg` whose permission is frozen (`r.perm.frozen = true`) and every `i < r.bytes.length`, `InImage (r.start + i)`.
--
--   Part of the instance layer of the constant-time ChaCha20-Poly1305 mission (namespace `ChachaPolyCt.Inst`): facts about its executable, kernel and environment shared by proofs of its contracts.
-- source:
--   the constant-time ChaCha20-Poly1305 mission's contracts over its executable (bundles Def_ChachaPolyCt_Calls and the other ChachaPolyCt bundles, on bundle Def_Arm64v080Ct_Contract), Google DeepMind code-verification arm64-semantics v0.80.0, commit 72cffaef (https://github.com/google-deepmind/code-verification/tree/72cffaefbd014bdc9dea1765251eb851cf02914a/arm64-semantics), a fact about the executable's image, its static data and its environment; ours

import Definitions.hex_24.hex_9d.Def_ChachaPolyCt_Calls

open Arm64 ChachaPolyCt

theorem ChachaPolyCt.Inst.frozen_inImage : ∀ r ∈ scriptImg.segments, r.perm.frozen = true →
    ∀ i, i < r.bytes.length → InImage (r.start + BitVec.ofNat 64 i) := by sorry
