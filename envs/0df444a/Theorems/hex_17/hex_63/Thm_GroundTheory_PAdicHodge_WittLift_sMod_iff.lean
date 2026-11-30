-- Prove2me | Theorems.hex_17.hex_63.Thm_GroundTheory_PAdicHodge_WittLift_sMod_iff
-- name    : GroundTheory.PAdicHodge.WittLift.sMod_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:15:35.471891+00:00
-- url     : https://prove2.me/theorems/17632a6c-0081-4204-8a5d-ab2ab3a9e755
-- title:
--   Witt Lift: s Mod iff
-- statement:
--   The Witt Lift construction uses the s Mod iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WittLift.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WittLift.lean#L20-L23

import Mathlib
import Definitions.hex_02.hex_80.Def_GroundTheory_PAdicHodge_SemilinearResidue
import Definitions.hex_f0.hex_42.Def_GroundTheory_PAdicHodge_WittLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.WittLift
open WittVector Finset Matrix
variable {p : ℕ} [hp : Fact p.Prime] {k : Type*}
local notation "𝕎" => WittVector p
variable [CommRing k] [CharP k p] [PerfectRing k p]
omit [CharP k p] [PerfectRing k p]

theorem GroundTheory.PAdicHodge.WittLift.sMod_iff (x y : 𝕎 k) (n : ℕ) :
    x ≡ y [SMOD ((Ideal.span {(p : 𝕎 k)}) ^ n • ⊤ : Submodule (𝕎 k) (𝕎 k))] ↔
      x - y ∈ Ideal.span {(p : 𝕎 k) ^ n} := by sorry
