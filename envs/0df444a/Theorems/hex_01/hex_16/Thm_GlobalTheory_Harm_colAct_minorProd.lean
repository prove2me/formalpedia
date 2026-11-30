-- Prove2me | Theorems.hex_01.hex_16.Thm_GlobalTheory_Harm_colAct_minorProd
-- name    : GlobalTheory.Harm.colAct_minorProd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T19:31:43.01643+00:00
-- url     : https://prove2.me/theorems/0116cab0-7227-495c-9630-344086899fe3
-- title:
--   Harm: col Act minor Prod
-- statement:
--   The Harm construction uses the col Act minor Prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/IsWeightedHomogeneousOfMemOrbitSpan.lean#L420-L424
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/IsWeightedHomogeneousOfMemOrbitSpan.lean#L420-L424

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
variable [Fintype κ] [DecidableEq κ]

theorem GlobalTheory.Harm.colAct_minorProd [Fintype T] (g : T → GL κ R) (c : T → Fin p → ℕ) (c' : T → Fin q → ℕ)
    (ε : T → Fin p → κ → R) (φ : T → Fin q → κ → R) :
    colAct R T p q κ g (minorProd c c' ε φ) =
      minorProd c c' (fun t a => covecAct (g t) (ε t a)) (fun t b => vecAct (g t) (φ t b)) := by sorry
