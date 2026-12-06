-- Prove2me | Theorems.hex_36.hex_69.Thm_GlobalTheory_tail_subst_small
-- name    : GlobalTheory.tail_subst_small
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:53:02.67287+00:00
-- url     : https://prove2.me/theorems/36691ea1-baa0-59ca-b597-be7385abe848
-- title:
--   Global Theory: tail subst small
-- statement:
--   The Global Theory construction uses the tail subst small property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TailSubstPAdicallySmallOfIntegralDifferential.lean#L9-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TailSubstPAdicallySmallOfIntegralDifferential.lean#L9-L56

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_6e.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AddMulLeOfPowLeOfLargeStatement
import Definitions.hex_8c.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvPowerSeriesEvalTruncSubstEqSumStatement
import Definitions.hex_a7.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffFinsuppProdConstFreeEqZeroOfDegreeLtStatement
import Definitions.hex_4f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowDvdEvalTruncOfHighOrderStatement
import Definitions.hex_93.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TailSubstPAdicallySmallOfIntegralDifferential
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat

theorem GlobalTheory.tail_subst_small : ∀ (p : ℕ) [Fact p.Prime] (B O Q : Type) [CommRing B] [CommRing Q] [CommRing O] [Algebra B Q] (θ : B →+* O), IsFrame p Q θ → ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (z : σ → B), (∀ i, ∃ N : ℕ, (p : B) ∣ z i ^ N) → ∀ (τ : Type) [Fintype τ] [DecidableEq τ] (u : τ → MvPowerSeries σ B) (f : MvPowerSeries τ Q), (∀ j, constantCoeff (u j) = 0) → DIn (⊤ : Ideal B) f → ∀ m : ℕ, ∃ M0 : ℕ, ∀ M ≥ M0, ∀ n : σ →₀ ℕ, ∃ b : B, MvPolynomial.eval (fun i => algebraMap B Q (z i)) (trunc' Q n (subst (up Q u) (f - (trunc' Q (Finsupp.equivFunOnFinite.symm fun _ => M) f : MvPowerSeries τ Q)))) = algebraMap B Q (p ^ m * b) := by sorry
