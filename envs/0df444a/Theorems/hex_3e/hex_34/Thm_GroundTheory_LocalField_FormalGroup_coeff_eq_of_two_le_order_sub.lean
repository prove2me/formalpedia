-- Prove2me | Theorems.hex_3e.hex_34.Thm_GroundTheory_LocalField_FormalGroup_coeff_eq_of_two_le_order_sub
-- name    : GroundTheory.LocalField.FormalGroup.coeff_eq_of_two_le_order_sub
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:52:45.552321+00:00
-- url     : https://prove2.me/theorems/3e346aa5-72c9-5c22-99d7-c2e15b22b3a3
-- title:
--   Formal Group: coeff eq of two le order sub
-- statement:
--   The Formal Group construction uses the coeff eq of two le order sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/FormalGroups/LubinTate.lean#L364-L370
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/FormalGroups/LubinTate.lean#L364-L370

import Mathlib
import Definitions.hex_cc.hex_80.Def_GroundTheory_LocalFields_FormalGroups_Basics
import Definitions.hex_32.hex_9e.Def_GroundTheory_LocalFields_FormalGroups_LubinTate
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
open MvPowerSeries
variable {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] {π : A}

theorem GroundTheory.LocalField.FormalGroup.coeff_eq_of_two_le_order_sub {σ : Type*} {φ ψ : MvPowerSeries σ A}
    (h : (2 : ℕ∞) ≤ order (φ - ψ)) {e : σ →₀ ℕ} (he : e.degree ≤ 1) : coeff e φ = coeff e ψ := by sorry
