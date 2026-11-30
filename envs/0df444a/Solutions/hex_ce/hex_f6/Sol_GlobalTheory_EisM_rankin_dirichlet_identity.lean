-- Prove2me | solution 1 for GlobalTheory.EisM.rankin_dirichlet_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:56:32.91449+00:00
-- url     : https://prove2.me/submissions/ab75c747-9775-4203-a849-4739b5772b62

import Mathlib
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_f8.hex_25.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RankinConvolutionCoeffStatement
import Definitions.hex_cb.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LseriesSummableTwistPowOfSqSummableStatement
import Definitions.hex_f6.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LseriesShiftTwistStatement
import Definitions.hex_d8.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LSeriesSummableBoundedMulOfSummableNormSqStatement
import Definitions.hex_08.hex_09.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LSeriesSummableMulDivisorSumStatement
import Definitions.hex_89.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LseriesSquaresEqStatement
import Definitions.hex_0e.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RankinDirichletSeriesIdentityHecke
import Theorems.hex_61.hex_26.Thm_GlobalTheory_T_convolution_twist_eq_convolution_squares
import Theorems.hex_b2.hex_d0.Thm_GlobalTheory_T_lSeriesSummable_bounded_mul_of_summable_sq_div
import Theorems.hex_21.hex_39.Thm_GlobalTheory_T_lSeriesSummable_twist_pow_of_summable_sq_div
import Theorems.hex_fc.hex_4c.Thm_GlobalTheory_T_lSeries_squares_eq_shift
import Theorems.hex_ec.hex_a8.Thm_GlobalTheory_T_lSeries_twist_natPow_eq_shift
import Theorems.hex_2c.hex_98.Thm_P2M_GlobalTheory_T_lSeriesSummable_mul_divisorSum__5663451b0c95


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup GlobalTheory.EisM UpperTheory.V.Af Filter Topology
open scoped MatrixGroups Real ComplexConjugate Manifold ModularForm
open GlobalTheory GlobalTheory.EisM
namespace GlobalTheory.EisM
theorem _root_.solution : ∀ (e : ℕ) (χ ψ θ g : ℕ → ℂ) (s : ℝ), 1 ≤ e → 0 < s → (∀ m n, ψ (m * n) = ψ m * ψ n) → (∀ m n, θ (m * n) = θ m * θ n) → (∀ n, ‖χ n‖ ≤ 1 ∧ ‖ψ n‖ ≤ 1 ∧ ‖θ n‖ ≤ 1) → (∀ m n : ℕ, 0 < m → 0 < n → g m * g n = ∑ δ ∈ (Nat.gcd m n).divisors, χ δ * (δ : ℂ) ^ (2 * e) * g (m * n / δ ^ 2)) → (∀ t : ℝ, 0 < t → Summable fun n : ℕ => ‖g n‖ ^ 2 / (n : ℝ) ^ (((2 * e + 1 : ℕ) : ℝ) + t)) → ∀ b : ℕ → ℂ, (∀ n, n ≠ 0 → b n = ∑ p ∈ n.divisorsAntidiagonal, ψ p.1 * (p.1 : ℂ) ^ (e - 1) * θ p.2) → LSeriesSummable (fun n => g n * b n) ((2 * (e : ℝ) + s : ℝ) : ℂ) ∧ LSeries (fun n => χ n * ψ n * θ n) ((e + 1 : ℕ) + 2 * s) * LSeries (fun n => g n * b n) ((2 * (e : ℝ) + s : ℝ) : ℂ) = LSeries (fun n => ψ n * g n) ((e + 1 : ℝ) + s : ℝ) * LSeries (fun n => θ n * g n) ((2 * (e : ℝ) + s : ℝ) : ℂ) := by
  intro e χ ψ θ g s he hs hψ hθ hn hg hsum b hb
  have hGB := GlobalTheory.T.lSeriesSummable_mul_divisorSum' e ψ θ g b s he hs (fun n => ⟨(hn n).2.1, (hn n).2.2⟩) hsum hb
  have hU := GlobalTheory.T.lSeriesSummable_twist_pow_of_summable_sq_div e ψ g s he hs (fun n => (hn n).2.1) hsum
  have hV := GlobalTheory.T.lSeriesSummable_bounded_mul_of_summable_sq_div e θ g s he hs (fun n => (hn n).2.2) hsum
  have hz := GlobalTheory.T.lSeries_squares_eq_shift e χ ψ θ s he hs hn
  refine ⟨hGB, ?_⟩
  rw [← hz.2, ← LSeries_convolution' hz.1 hGB, ← GlobalTheory.T.lSeries_twist_natPow_eq_shift e ψ g s he, ← LSeries_convolution' hU hV]
  exact LSeries_congr (fun {n} hn0 => (GlobalTheory.T.convolution_twist_eq_convolution_squares e χ ψ θ g b hψ hθ hg hb n hn0).symm) _
end GlobalTheory.EisM
