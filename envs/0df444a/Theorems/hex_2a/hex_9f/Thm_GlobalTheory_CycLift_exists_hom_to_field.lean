-- Prove2me | Theorems.hex_2a.hex_9f.Thm_GlobalTheory_CycLift_exists_hom_to_field
-- name    : GlobalTheory.CycLift.exists_hom_to_field
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:55:01.417109+00:00
-- url     : https://prove2.me/theorems/2a9fbf78-4b0a-5613-8527-70230d796e4b
-- title:
--   Cyc Lift: exists hom to field
-- statement:
--   The Cyc Lift construction uses the exists hom to field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRingHomCyclotomicAwayToFieldPrimitiveRoot.lean#L9-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRingHomCyclotomicAwayToFieldPrimitiveRoot.lean#L9-L41

import Mathlib
import Definitions.hex_5b.hex_d7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__SiegelToroidalIntegral_e42d91fa8fb07a06
import Definitions.hex_1d.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompleteDvrLift
import Definitions.hex_db.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingHomCyclotomicAwayToFieldPrimitiveRoot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SiegelTor
open GlobalTheory GlobalTheory.CycLift

theorem GlobalTheory.CycLift.exists_hom_to_field : ∀ (M : ℕ), M ≠ 0 → ∀ (K : Type) [Field K] (y : K), IsPrimitiveRoot y M → IsUnit (M : K) →
    ∃ β : cycAway M →+* K, β (zetaAway M) = y := by sorry
