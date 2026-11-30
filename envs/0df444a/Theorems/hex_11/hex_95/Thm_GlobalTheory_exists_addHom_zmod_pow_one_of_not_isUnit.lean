-- Prove2me | Theorems.hex_11.hex_95.Thm_GlobalTheory_exists_addHom_zmod_pow_one_of_not_isUnit
-- name    : GlobalTheory.exists_addHom_zmod_pow_one_of_not_isUnit
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:20:56.927517+00:00
-- url     : https://prove2.me/theorems/1195912b-67f9-44a9-8cef-a9ec2f501e31
-- title:
--   Global Theory: exists add Hom zmod pow one of not is Unit
-- statement:
--   The Global Theory construction uses the exists add Hom zmod pow one of not is Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsAddHomZmodPrimePowOneOfNotIsUnit.lean#L38-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsAddHomZmodPrimePowOneOfNotIsUnit.lean#L38-L96

import Mathlib
import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolyApproxZeroPadic
import Definitions.hex_1e.hex_51.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAddHomZmodPrimePowOneOfNotIsUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Cong
open GlobalTheory

theorem GlobalTheory.exists_addHom_zmod_pow_one_of_not_isUnit :
    ∀ (R : Type) [CommRing R] [IsDomain R] [CharZero R] (l m : ℕ), l.Prime → ¬ IsUnit (l : R) →
      ∃ φ : R →+ ZMod (l ^ m), φ 1 = 1 ∧ ∀ x, φ ((l : R) ^ m * x) = 0 := by sorry
