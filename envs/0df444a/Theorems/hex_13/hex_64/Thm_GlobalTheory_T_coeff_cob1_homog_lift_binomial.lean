-- Prove2me | Theorems.hex_13.hex_64.Thm_GlobalTheory_T_coeff_cob1_homog_lift_binomial
-- name    : GlobalTheory.T.coeff_cob1_homog_lift_binomial
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:24:25.697281+00:00
-- url     : https://prove2.me/theorems/1364ac4b-c472-5803-bbb3-85d069f84dd2
-- title:
--   T: coeff cob1 homog lift binomial
-- statement:
--   The T construction uses the coeff cob1 homog lift binomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffCob1HomogLiftBinomialStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffCob1HomogLiftBinomialStatement.lean#L6-L7

import Mathlib
import Definitions.hex_0d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffCob1HomogLiftBinomial
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_2e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffCob1HomogLiftBinomialStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.coeff_cob1_homog_lift_binomial : ∀ (B O Q : Type) [CommRing B] [CommRing Q] [CommRing O] [Algebra B Q] (θ : B →+* O) (d : ℕ) (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) B), IsLift θ μ → ∀ (m : ℕ) (h : MvPowerSeries (Fin d) Q), m ≠ 0 → (∀ α : Fin d →₀ ℕ, α.degree ≠ m → coeff α h = 0) → ∀ a e : Fin d →₀ ℕ, (a + e).degree ≤ m → coeff (Finsupp.sumElim a e) (cob1 (up Q μ) h) = if a ≠ 0 ∧ e ≠ 0 then (∏ i, Nat.choose ((a + e) i) (a i) : Q) * coeff (a + e) h else 0 := by sorry
