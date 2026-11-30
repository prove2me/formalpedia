-- Prove2me | Theorems.hex_01.hex_2b.Thm_GlobalTheory_Harm_colSubst_minorProd
-- name    : GlobalTheory.Harm.colSubst_minorProd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T21:01:53.481392+00:00
-- url     : https://prove2.me/theorems/012b3f25-9a00-4969-ba98-dbeb31af0be1
-- title:
--   Harm: col Subst minor Prod
-- statement:
--   The Harm construction uses the col Subst minor Prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/IsWeightedHomogeneousOfMemOrbitSpan.lean#L317-L329
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/IsWeightedHomogeneousOfMemOrbitSpan.lean#L317-L329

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
variable [Fintype κ] [Fintype κ'] [Fintype κ'']

theorem GlobalTheory.Harm.colSubst_minorProd [Fintype T] (A : T → Matrix κ κ' R) (B : T → Matrix κ' κ R)
    (c : T → Fin p → ℕ) (c' : T → Fin q → ℕ) (ε : T → Fin p → κ → R) (φ : T → Fin q → κ → R) :
    colSubst A B (minorProd c c' ε φ) =
      minorProd c c' (fun t a => ε t a ᵥ* A t) (fun t b => B t *ᵥ φ t b) := by sorry
