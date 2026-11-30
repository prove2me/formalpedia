-- Prove2me | Theorems.hex_05.hex_36.Thm_GroundTheory_PAdicHodge_WittLift_eq_zero_of_forall_mem
-- name    : GroundTheory.PAdicHodge.WittLift.eq_zero_of_forall_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:45:49.069556+00:00
-- url     : https://prove2.me/theorems/05364a8d-5960-4fb5-a460-7f5e09f4aabf
-- title:
--   Witt Lift: eq zero of forall mem
-- statement:
--   The Witt Lift construction uses the eq zero of forall mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WittLift.lean#L45-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/WittLift.lean#L45-L48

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

theorem GroundTheory.PAdicHodge.WittLift.eq_zero_of_forall_mem (x : 𝕎 k) (h : ∀ n, x ∈ Ideal.span {(p : 𝕎 k) ^ n}) : x = 0 := by sorry
