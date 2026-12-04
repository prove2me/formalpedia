-- Prove2me | Theorems.hex_41.hex_0a.Thm_GlobalTheory_SubstMod_order_pow_sub_pow
-- name    : GlobalTheory.SubstMod.order_pow_sub_pow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:41:06.237924+00:00
-- url     : https://prove2.me/theorems/410aafa4-dbc3-5737-bd82-358d78f6fe99
-- title:
--   Subst Mod: order pow sub pow
-- statement:
--   The Subst Mod construction uses the order pow sub pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MvPowerSeriesSubstCoeffSubMemIdeal.lean#L23-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MvPowerSeriesSubstCoeffSubMemIdeal.lean#L23-L30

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

theorem GlobalTheory.SubstMod.order_pow_sub_pow {R τ : Type} [CommRing R] (u l : MvPowerSeries τ R)
    (hu : constantCoeff u = 0) (hl : constantCoeff l = 0) (hul : (2 : ℕ∞) ≤ (u - l).order)
    (n : ℕ) : (n : ℕ∞) + 1 ≤ (u ^ n - l ^ n).order := by sorry
