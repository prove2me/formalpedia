-- Prove2me | Theorems.hex_35.hex_cd.Thm_GlobalTheory_Harm_partOf_eq_add
-- name    : GlobalTheory.Harm.partOf_eq_add
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T19:33:41.418039+00:00
-- url     : https://prove2.me/theorems/35cd0d83-5c1a-47ca-bf29-b408c0585fbe
-- title:
--   Harm: part Of eq add
-- statement:
--   The Harm construction uses the part Of eq add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/IsWeightedHomogeneousOfMemOrbitSpan.lean#L199-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/IsWeightedHomogeneousOfMemOrbitSpan.lean#L199-L207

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

theorem GlobalTheory.Harm.partOf_eq_add {m : ℕ} (c : Fin m → ℕ) (i : Fin m) :
    partOf c i = c i + if h : i.val + 1 < m then partOf c ⟨i.val + 1, h⟩ else 0 := by sorry
