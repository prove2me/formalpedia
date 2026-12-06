-- Prove2me | solution 2 for GlobalTheory.T.hasVal_subst_polynomial_eval
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T22:22:08.403883+00:00
-- url     : https://prove2.me/submissions/46939bb3-dafe-4b4b-a663-19d790d6d013

import Mathlib
import Definitions.hex_80.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasValSubstPoly
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_7a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasValSubstPolyStatement
import Theorems.hex_9d.hex_c9.Thm_GlobalTheory_QLog_hasVal_subst_poly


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
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (B O Q : Type) [CommRing B] [CommRing Q] [CommRing O] [Algebra B Q] (θ : B →+* O), IsFrame p Q θ → ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (z : σ → B), (∀ i, ∃ N : ℕ, (p : B) ∣ z i ^ N) → ∀ E : MvPowerSeries σ B →ₐ[B] B, IsEval p z E → ∀ (τ : Type) [Fintype τ] [DecidableEq τ] (u : τ → MvPowerSeries σ B), (∀ j, constantCoeff (u j) = 0) → ∀ g : MvPolynomial τ Q, HasVal p z (subst (up Q u) (g : MvPowerSeries τ Q)) (MvPolynomial.eval (fun j => algebraMap B Q (E (u j))) g) := by
  first | exact @GlobalTheory.QLog.hasVal_subst_poly | exact GlobalTheory.QLog.hasVal_subst_poly | (intros; apply GlobalTheory.QLog.hasVal_subst_poly <;> assumption)
end _root_.GlobalTheory.T
