-- Prove2me | Theorems.hex_1f.hex_6e.Thm_GroundTheory_LocalField_FormalGroup_eq_coeff_of_two_le_order_sub
-- name    : GroundTheory.LocalField.FormalGroup.eq_coeff_of_two_le_order_sub
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:25:40.600127+00:00
-- url     : https://prove2.me/theorems/1f6e17a9-038c-5c7c-bf6d-36e1cb17772f
-- title:
--   Formal Group: eq coeff of two le order sub
-- statement:
--   The Formal Group construction uses the eq coeff of two le order sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/FormalGroups/TwistedLift.lean#L131-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/FormalGroups/TwistedLift.lean#L131-L137

import Mathlib
import Definitions.hex_76.hex_45.Def_GroundTheory_LocalFields_FormalGroups_LubinTateGroup
import Definitions.hex_52.hex_7c.Def_GroundTheory_LocalFields_FormalGroups_TwistedLift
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
variable {B : Type*} [CommRing B] (σ : B →+* B) {ι : Type*}
variable [Finite ι] {u π : B} {f g : PowerSeries B}
  (hf0 : PowerSeries.constantCoeff f = 0) (hf1 : PowerSeries.coeff 1 f = π)
  (hg0 : PowerSeries.constantCoeff g = 0) (hg1 : PowerSeries.coeff 1 g = u * π)
variable (hreg : ∀ x : B, π * x = 0 → x = 0)
  (hT : ∀ d : ℕ, 2 ≤ d → Function.Bijective (twistOp σ u π d))
  (hdiv : ∀ (φ : MvPowerSeries ι B) (e : ι →₀ ℕ), π ∣ coeff e (twistedDefect σ g f φ))
omit [Finite ι]

theorem GroundTheory.LocalField.FormalGroup.eq_coeff_of_two_le_order_sub {φ ψ : MvPowerSeries ι B}
    (h : (2 : ℕ∞) ≤ order (φ - ψ)) {e : ι →₀ ℕ} (he : e.degree ≤ 1) : coeff e φ = coeff e ψ := by sorry
