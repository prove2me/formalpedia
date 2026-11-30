-- Prove2me | Theorems.hex_2a.hex_4a.Thm_GroundTheory_LocalField_FormalGroup_exists_sub_mul_eq
-- name    : GroundTheory.LocalField.FormalGroup.exists_sub_mul_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:48:36.951208+00:00
-- url     : https://prove2.me/theorems/2a4a9d08-c229-4b4d-8077-fb1effb11bcf
-- title:
--   Formal Group: exists sub mul eq
-- statement:
--   The Formal Group construction uses the exists sub mul eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/FormalGroups/FrobeniusTwist.lean#L143-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/FormalGroups/FrobeniusTwist.lean#L143-L146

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
variable {A B : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [Algebra A B]
  [Finite (ResidueField A)] [IsAlgClosed (ResidueField B)]
  (σ : B →ₐ[A] B)
  (hσ : ∀ x : B, residue B (σ x) = residue B x ^ Nat.card (ResidueField A))
variable {π : A} (hπB : Irreducible (algebraMap A B π))
include hσ hπB

theorem GroundTheory.LocalField.FormalGroup.exists_sub_mul_eq [IsAdicComplete (maximalIdeal B) B] (v c : B) :
    ∃ x, σ x - v * x = c := by sorry
