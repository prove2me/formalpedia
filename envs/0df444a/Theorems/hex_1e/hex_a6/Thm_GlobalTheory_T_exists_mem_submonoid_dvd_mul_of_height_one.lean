-- Prove2me | Theorems.hex_1e.hex_a6.Thm_GlobalTheory_T_exists_mem_submonoid_dvd_mul_of_height_one
-- name    : GlobalTheory.T.exists_mem_submonoid_dvd_mul_of_height_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:19:44.028898+00:00
-- url     : https://prove2.me/theorems/1ea6e007-176d-5aa2-a316-968a2e6ad005
-- title:
--   T: exists mem submonoid dvd mul of height one
-- statement:
--   The T construction uses the exists mem submonoid dvd mul of height one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMemSubmonoidDvdMulOfForallHeightEqOneStatement.lean#L7-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMemSubmonoidDvdMulOfForallHeightEqOneStatement.lean#L7-L11

import Mathlib
import Definitions.hex_44.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemSubmonoidDvdMulOfForallHeightEqOne
import Mathlib
import Definitions.hex_1d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemRangeOfForallHeightEqOneOfIsReflexive
import Definitions.hex_4f.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemSubmonoidDvdMulOfForallHeightEqOneStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_mem_submonoid_dvd_mul_of_height_one : ∀ (B : Type) [CommRing B] [IsDomain B] [IsNoetherianRing B] [IsIntegrallyClosed B]
    (S : Submonoid B), (0 : B) ∉ S → ∀ x y : B, y ≠ 0 →
    (∀ Q : Ideal B, Q.IsPrime → Q.height = 1 → y ∈ Q → Disjoint (S : Set B) (Q : Set B) →
      ∃ t ∉ Q, y ∣ t * x) → ∃ u ∈ S, y ∣ u * x := by sorry
