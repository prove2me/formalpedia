-- Prove2me | Theorems.hex_11.hex_88.Thm_GlobalTheory_Harm_map_minorProd
-- name    : GlobalTheory.Harm.map_minorProd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T19:31:54.940937+00:00
-- url     : https://prove2.me/theorems/11884937-0778-49a1-980d-4e9a925ad699
-- title:
--   Harm: map minor Prod
-- statement:
--   The Harm construction uses the map minor Prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/IsWeightedHomogeneousOfMemOrbitSpan.lean#L148-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/IsWeightedHomogeneousOfMemOrbitSpan.lean#L148-L158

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

theorem GlobalTheory.Harm.map_minorProd [Fintype T] (f : R →+* S) (c : T → Fin p → ℕ) (c' : T → Fin q → ℕ)
    (ε : T → Fin p → κ → R) (φ : T → Fin q → κ → R) :
    MvPolynomial.map f (minorProd c c' ε φ) =
      minorProd c c' (fun t a => f ∘ ε t a) (fun t b => f ∘ φ t b) := by sorry
