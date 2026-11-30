-- Prove2me | solution 1 for GroundTheory.LocalField.FormalGroup.one_lt_card_residueField
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T14:58:54.14597+00:00
-- url     : https://prove2.me/submissions/d97f0d8a-f8e2-4461-ad1e-69cc10631b9b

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
namespace GroundTheory.LocalField.FormalGroup
theorem _root_.solution : 1 < Nat.card (ResidueField A) :=
  Finite.one_lt_card
end GroundTheory.LocalField.FormalGroup
