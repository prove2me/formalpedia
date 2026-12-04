-- Prove2me | Theorems.hex_30.hex_c6.Thm_GlobalTheory_DivMono_coeff_finsuppProd_eq_zero_of_degree_lt
-- name    : GlobalTheory.DivMono.coeff_finsuppProd_eq_zero_of_degree_lt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:46:16.090502+00:00
-- url     : https://prove2.me/theorems/30c67a37-c833-5438-a4e2-112de2319dd1
-- title:
--   Div Mono: coeff finsupp Prod eq zero of degree lt
-- statement:
--   The Div Mono construction uses the coeff finsupp Prod eq zero of degree lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffFinsuppProdConstFreeEqZeroOfDegreeLt.lean#L6-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffFinsuppProdConstFreeEqZeroOfDegreeLt.lean#L6-L16

import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_c5.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffFinsuppProdConstFreeEqZeroOfDegreeLt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open GlobalTheory GlobalTheory.DivMono

theorem GlobalTheory.DivMono.coeff_finsuppProd_eq_zero_of_degree_lt :
    ∀ (R : Type) [CommRing R] (σ τ : Type) (u : τ → MvPowerSeries σ R), (∀ j, constantCoeff (u j) = 0) →
      ∀ (α : τ →₀ ℕ) (β : σ →₀ ℕ), β.degree < α.degree → coeff β (α.prod fun j e => u j ^ e) = 0 := by sorry
