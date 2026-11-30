-- Prove2me | Theorems.hex_19.hex_75.Thm_GroundTheory_LocalField_FormalGroup_map_residue_map_eq_X_pow
-- name    : GroundTheory.LocalField.FormalGroup.map_residue_map_eq_X_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:48:13.456995+00:00
-- url     : https://prove2.me/theorems/1975da98-e862-55fc-a789-f97cb9050b95
-- title:
--   Formal Group: map residue map eq X pow
-- statement:
--   The Formal Group construction uses the map residue map eq X pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/FormalGroups/OverUnramified.lean#L152-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/FormalGroups/OverUnramified.lean#L152-L166

import Mathlib
import Definitions.hex_bf.hex_ba.Def_GroundTheory_LocalFields_FormalGroups_FrobeniusTwist
import Definitions.hex_52.hex_7c.Def_GroundTheory_LocalFields_FormalGroups_TwistedLift
import Definitions.hex_01.hex_00.Def_GroundTheory_LocalFields_FormalGroups_OverUnramified
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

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
open MvPowerSeries IsLocalRing
variable {A B : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Finite (ResidueField A)]
  [CommRing B] [IsDomain B] [IsDiscreteValuationRing B] [Algebra A B]
  (σ : B →ₐ[A] B)
omit [Finite (ResidueField A)]

theorem GroundTheory.LocalField.FormalGroup.map_residue_map_eq_X_pow {π : A} (hmem : algebraMap A B π ∈ maximalIdeal B)
    {f : PowerSeries A} (hf : IsLubinTateSeries π f) :
    PowerSeries.map (residue B) (PowerSeries.map (algebraMap A B) f) =
      PowerSeries.X ^ Nat.card (ResidueField A) := by sorry
