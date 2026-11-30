-- Prove2me | Theorems.hex_32.hex_7f.Thm_GlobalTheory_HTPair_ptIdeal_bot
-- name    : GlobalTheory.HTPair.ptIdeal_bot
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:02:14.087445+00:00
-- url     : https://prove2.me/theorems/327f97b3-6db5-42ef-8414-04286336a570
-- title:
--   HTPair: pt Ideal bot
-- statement:
--   The HTPair construction uses the pt Ideal bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsRetractionMulP.lean#L132-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsRetractionMulP.lean#L132-L137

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

theorem GlobalTheory.HTPair.ptIdeal_bot {O A : Type} [CommRing O] [CommRing A] [HopfAlgebra O A] :
    ptIdeal (⊥ : Subgroup (WithConv (A →ₐ[O] O))) = augIdeal O A := by sorry
