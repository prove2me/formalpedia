-- Prove2me | Theorems.hex_3c.hex_9c.Thm_GlobalTheory_HTPair_QuotTower_kerIdeal_full
-- name    : GlobalTheory.HTPair.QuotTower.kerIdeal_full
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:17:55.272848+00:00
-- url     : https://prove2.me/theorems/3c9c97e0-a951-46b5-8bde-2bb6f2aec9ae
-- title:
--   Quot Tower: ker Ideal full
-- statement:
--   The Quot Tower construction uses the ker Ideal full property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsRetractionMulP.lean#L104-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsRetractionMulP.lean#L104-L107

import Mathlib
import Definitions.hex_d3.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToSpanSingletonConstGenInjective
import Definitions.hex_64.hex_15.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRetractionMulP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Coalgebra
open GlobalTheory GlobalTheory.HTPair
open GlobalTheory.PDiv
attribute [instance] QuotTower.commRing QuotTower.hopf QuotTower.cocomm QuotTower.finite
  QuotTower.projective

theorem GlobalTheory.HTPair.QuotTower.kerIdeal_full {p : ℕ} {O : Type} [CommRing O] (G : PDivGroup p O) (m : ℕ) :
    kerIdeal ((QuotTower.full G).j m) = torsionIdeal O (G.A (m + 1)) p := by sorry
