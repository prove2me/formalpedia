-- Prove2me | Theorems.hex_0a.hex_3e.Thm_GlobalTheory_Harm_map_xForm
-- name    : GlobalTheory.Harm.map_xForm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T19:31:51.723653+00:00
-- url     : https://prove2.me/theorems/0a3e0c85-5afc-429b-a546-fd74c8463ad5
-- title:
--   Harm: map x Form
-- statement:
--   The Harm construction uses the map x Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/IsWeightedHomogeneousOfMemOrbitSpan.lean#L132-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/IsWeightedHomogeneousOfMemOrbitSpan.lean#L132-L133

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix
open GlobalTheory GlobalTheory.Harm
variable {R S : Type*} [CommRing R] [CommRing S] {T : Type*} {p q n : ℕ} {κ κ' κ'' : Type*}
variable [Fintype κ]

theorem GlobalTheory.Harm.map_xForm (f : R →+* S) (t : T) (a : Fin p) (ε : κ → R) :
    MvPolynomial.map f (xForm t a ε : Poly R T p q κ) = xForm t a (f ∘ ε) := by sorry
