-- Prove2me | Theorems.hex_33.hex_63.Thm_GroundTheory_LocalField_FormalGroup_smodEq_pow_iff_sub_mem
-- name    : GroundTheory.LocalField.FormalGroup.smodEq_pow_iff_sub_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:48:08.005296+00:00
-- url     : https://prove2.me/theorems/3363e2f8-afb6-5c7a-b206-72790a4b2404
-- title:
--   Formal Group: smod Eq pow iff sub mem
-- statement:
--   The Formal Group construction uses the smod Eq pow iff sub mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/FormalGroups/FrobeniusTwist.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/FormalGroups/FrobeniusTwist.lean#L12-L14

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

theorem GroundTheory.LocalField.FormalGroup.smodEq_pow_iff_sub_mem {x y : R} {n : ℕ} :
    x ≡ y [SMOD (I ^ n • ⊤ : Submodule R R)] ↔ x - y ∈ I ^ n := by sorry
