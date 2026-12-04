-- Prove2me | Theorems.hex_2f.hex_af.Thm_GlobalTheory_SubstMod_order_monoProd_sub
-- name    : GlobalTheory.SubstMod.order_monoProd_sub
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:41:00.814656+00:00
-- url     : https://prove2.me/theorems/2faf9f64-2c9f-5d02-8e10-e482081b6024
-- title:
--   Subst Mod: order mono Prod sub
-- statement:
--   The Subst Mod construction uses the order mono Prod sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MvPowerSeriesSubstCoeffSubMemIdeal.lean#L32-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MvPowerSeriesSubstCoeffSubMemIdeal.lean#L32-L43

import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_18.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrderProdSubProd
import Definitions.hex_1e.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvPowerSeriesSubstCoeffSubMemIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog
open GlobalTheory GlobalTheory.SubstMod

theorem GlobalTheory.SubstMod.order_monoProd_sub {R σ τ : Type} [CommRing R] (u l : σ → MvPowerSeries τ R)
    (hu : ∀ s, constantCoeff (u s) = 0) (hl : ∀ s, constantCoeff (l s) = 0)
    (hul : ∀ s, (2 : ℕ∞) ≤ (u s - l s).order) (α : σ →₀ ℕ) :
    (α.degree : ℕ∞) + 1 ≤
      ((α.prod fun s e => u s ^ e) - α.prod fun s e => l s ^ e).order := by sorry
