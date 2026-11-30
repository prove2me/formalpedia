-- Prove2me | Theorems.hex_00.hex_ff.Thm_GroundTheory_LocalField_FormalGroup_exists_eq_zero_of_approx
-- name    : GroundTheory.LocalField.FormalGroup.exists_eq_zero_of_approx
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:52:43.620919+00:00
-- url     : https://prove2.me/theorems/00ffd875-a6e4-5fa5-818d-585e60845c54
-- title:
--   Formal Group: exists eq zero of approx
-- statement:
--   The Formal Group construction uses the exists eq zero of approx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/FormalGroups/FrobeniusTwist.lean#L21-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/FormalGroups/FrobeniusTwist.lean#L21-L43

import Mathlib
import Definitions.hex_35.hex_0e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsLimitOfApprox
import Definitions.hex_bf.hex_ba.Def_GroundTheory_LocalFields_FormalGroups_FrobeniusTwist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.LocalField GroundTheory.LocalField.FormalGroup
open IsLocalRing
variable {R : Type*} [CommRing R] (I : Ideal R)

theorem GroundTheory.LocalField.FormalGroup.exists_eq_zero_of_approx [IsAdicComplete I R] (F : R → R)
    (hF : ∀ n x y, x - y ∈ I ^ n → F x - F y ∈ I ^ n)
    (hstep : ∀ n x, F x ∈ I ^ n → ∃ y, y - x ∈ I ^ n ∧ F y ∈ I ^ (n + 1))
    {m : ℕ} {x₀ : R} (h₀ : F x₀ ∈ I ^ m) : ∃ x, F x = 0 ∧ x - x₀ ∈ I ^ m := by sorry
