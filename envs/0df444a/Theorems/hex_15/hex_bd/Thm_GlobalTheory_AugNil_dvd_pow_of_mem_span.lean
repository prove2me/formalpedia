-- Prove2me | Theorems.hex_15.hex_bd.Thm_GlobalTheory_AugNil_dvd_pow_of_mem_span
-- name    : GlobalTheory.AugNil.dvd_pow_of_mem_span
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:55:48.854428+00:00
-- url     : https://prove2.me/theorems/15bd885f-607c-5870-8299-3a3636e11ff8
-- title:
--   Aug Nil: dvd pow of mem span
-- statement:
--   The Aug Nil construction uses the dvd pow of mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPDivGroupChartLevelOneNilpotentModP.lean#L26-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPDivGroupChartLevelOneNilpotentModP.lean#L26-L37

import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_62.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPDivGroupChartLevelOneNilpotentModP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open GlobalTheory GlobalTheory.AugNil

theorem GlobalTheory.AugNil.dvd_pow_of_mem_span {A : Type} [CommRing A] {d : ℕ} (x : Fin d → A) (p : A) (N₀ : ℕ)
    (hx : ∀ i, p ∣ x i ^ N₀) (a : A) (ha : a ∈ Ideal.span (Set.range x)) :
    p ∣ a ^ (d * N₀ + 1) := by sorry
