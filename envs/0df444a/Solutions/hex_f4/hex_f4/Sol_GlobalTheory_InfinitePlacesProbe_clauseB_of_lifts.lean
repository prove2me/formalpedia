-- Prove2me | solution 1 for GlobalTheory.InfinitePlacesProbe.clauseB_of_lifts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:18:51.460333+00:00
-- url     : https://prove2.me/submissions/6397529d-79fb-4d12-8c02-0b7a8cee8ac5

import Mathlib
import Definitions.hex_41.hex_e5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_FunctionalLowerBoundOfConditionsNumeric
import Definitions.hex_00.hex_f5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefExample
import Definitions.hex_3f.hex_4c.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_FreeLiftMetric
import Definitions.hex_70.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualMatrixMetricMeans
import Definitions.hex_a8.hex_f0.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_LeafIPOfTwoConstants
import Theorems.hex_fc.hex_1a.Thm_GlobalTheory_Proof_DualMatrixMetricMeans_meanInf_const


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.DivisionValues Formalism.PairingDivisionLocalBalance Formalism.HN
noncomputable section
open GlobalTheory GlobalTheory.InfinitePlacesProbe
variable {K : Type} [Field K] [NumberField K] [StarRing K] {Bs : DefBase K} {Df : DefSide Bs}
namespace GlobalTheory.InfinitePlacesProbe
theorem _root_.solution [IsTotallyComplex K] {Df' : DefSide Bs} (S : IndefData Df) (S' : IndefData Df') (N : IndefNum Bs)
    (O : FunData K Df) {C b : ℝ} (hC : 0 ≤ C) (hb : 1 ≤ b) (hl : LevelLink S S') (h6 : S'.L6 N)
    (hm : Fintype.card Bs.J ≤ O.m) (hN : ∀ j, -(3 * C * O.f * (O.N : ℝ) ^ 2 * Real.log b) ≤ N.l6 j) :
    ClauseB S O C b := by
  refine ⟨fun _ => _, fun v p _ => ?_, (GlobalTheory.Proof.DualMatrixMetricMeans.meanInf_const _).ge⟩
  have h1 := Real.log_nonneg hb
  have h2 : ∑ _j : Bs.J, -(3 * C * O.f * (O.N : ℝ) ^ 2 * Real.log b) ≤ ∑ j, Real.log (S.lam j Bs.μ0 p v) :=
    Finset.sum_le_sum fun j _ => (hN j).trans (by rw [hl.2.2]; exact h6 j p v)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
  have h3 : (Fintype.card Bs.J : ℝ) ≤ O.m := by exact_mod_cast hm
  have h4 : 0 ≤ 3 * C * O.f * (O.N : ℝ) ^ 2 * Real.log b := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h3 h4]
end GlobalTheory.InfinitePlacesProbe
