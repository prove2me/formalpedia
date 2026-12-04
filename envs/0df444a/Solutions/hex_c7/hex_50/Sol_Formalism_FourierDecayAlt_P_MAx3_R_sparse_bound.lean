-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.R.sparse_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:58:31.804469+00:00
-- url     : https://prove2.me/submissions/5f6e6e67-cf9b-4b01-96fd-1cd5b9c167c3

import Mathlib
import Definitions.hex_57.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RhoAntitoneOfInterlacing
import Definitions.hex_8b.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuasiDeterminantFromEntries
import Definitions.hex_a9.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ResidueForm
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_82.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_L0ConstantPartCommute
import Definitions.hex_43.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FreeOf2RmatrixTranspose
import Definitions.hex_4d.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EnergyEstimateFromParts
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_e0.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelWordsAssemble
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_2e.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleInv
import Definitions.hex_66.hex_df.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleSS
import Definitions.hex_67.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionInsertionDiagonalCompat
import Definitions.hex_8d.hex_f0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ScalarCommuteTransposedRMatrixEntry
import Definitions.hex_74.hex_c2.Def_Formalism_HermitianCurvature_StatementFr
import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_c8.hex_7c.Def_Formalism_HermitianCurvature_StatementR
import Definitions.hex_1c.hex_6e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PolyInMul
import Definitions.hex_6c.hex_ca.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsAdmissibleSplittingCharPairMulTwist

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.R
open Finset
namespace Formalism.FourierDecayAlt.P.MAx3.R
theorem _root_.solution {ι α : Type} [Fintype ι] [DecidableEq ι] (T : Finset α) (Pr : α → ι → ι → Prop)
    [∀ m i i', Decidable (Pr m i i')]
    (hu1 : ∀ m i i₁ i₂, Pr m i i₁ → Pr m i i₂ → i₁ = i₂) (hu2 : ∀ m i₁ i₂ i', Pr m i₁ i' → Pr m i₂ i' → i₁ = i₂)
    (κ : α → ι → ι → ℂ) (t σ : ι → ℝ) (β : α → ι → ℝ) (ht : ∀ i, 0 ≤ t i) (hσ : ∀ i, 0 ≤ σ i)
    (hβ : ∀ m ∈ T, ∀ i i', Pr m i i' → t i * ‖κ m i i'‖ ^ 2 ≤ σ i' * β m i') (hβ0 : ∀ m i', 0 ≤ β m i')
    (C : ℝ) (hC : ∀ i', (T.card : ℝ) * ∑ m ∈ T, β m i' ≤ C) (v : ι → ℂ) :
    ∑ i, t i * ‖∑ m ∈ T, ∑ i', (if Pr m i i' then κ m i i' else 0) * v i'‖ ^ 2 ≤ C * ∑ i', σ i' * ‖v i'‖ ^ 2 := by

  have hone : ∀ m i, ‖∑ i', (if Pr m i i' then κ m i i' else 0) * v i'‖ ^ 2 =
      ∑ i', (if Pr m i i' then ‖κ m i i'‖ ^ 2 * ‖v i'‖ ^ 2 else 0) := by
    intro m i
    by_cases h : ∃ i', Pr m i i'
    · obtain ⟨i0, h0⟩ := h
      rw [sum_eq_single i0, sum_eq_single i0]
      · rw [if_pos h0, if_pos h0, norm_mul, mul_pow]
      · intro b _ hb; rw [if_neg (fun hb' => hb (hu1 m i b i0 hb' h0))]
      · simp
      · intro b _ hb; rw [if_neg (fun hb' => hb (hu1 m i b i0 hb' h0))]; simp
      · simp
    · push Not at h
      rw [sum_eq_zero fun i' _ => by rw [if_neg (h i')]; simp, sum_eq_zero fun i' _ => by rw [if_neg (h i')]]
      simp
  have hcs : ∀ i, ‖∑ m ∈ T, ∑ i', (if Pr m i i' then κ m i i' else 0) * v i'‖ ^ 2 ≤
      (T.card : ℝ) * ∑ m ∈ T, ∑ i', (if Pr m i i' then ‖κ m i i'‖ ^ 2 * ‖v i'‖ ^ 2 else 0) := by
    intro i
    calc ‖∑ m ∈ T, ∑ i', (if Pr m i i' then κ m i i' else 0) * v i'‖ ^ 2
        ≤ (∑ m ∈ T, ‖∑ i', (if Pr m i i' then κ m i i' else 0) * v i'‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ ≤ (T.card : ℝ) * ∑ m ∈ T, ‖∑ i', (if Pr m i i' then κ m i i' else 0) * v i'‖ ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ = _ := by simp_rw [hone]
  calc ∑ i, t i * ‖∑ m ∈ T, ∑ i', (if Pr m i i' then κ m i i' else 0) * v i'‖ ^ 2
      ≤ ∑ i, t i * ((T.card : ℝ) * ∑ m ∈ T, ∑ i', (if Pr m i i' then ‖κ m i i'‖ ^ 2 * ‖v i'‖ ^ 2 else 0)) :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hcs i) (ht i)
    _ = (T.card : ℝ) * ∑ m ∈ T, ∑ i', ‖v i'‖ ^ 2 * ∑ i, (if Pr m i i' then t i * ‖κ m i i'‖ ^ 2 else 0) := by
        rw [mul_sum]
        simp_rw [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun m _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun i' _ => ?_
        refine sum_congr rfl fun i _ => ?_
        split_ifs <;> ring
    _ ≤ (T.card : ℝ) * ∑ m ∈ T, ∑ i', ‖v i'‖ ^ 2 * (σ i' * β m i') := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        refine sum_le_sum fun m hm => sum_le_sum fun i' _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        by_cases h : ∃ i, Pr m i i'
        · obtain ⟨i0, h0⟩ := h
          rw [sum_eq_single i0, if_pos h0]
          · exact hβ m hm i0 i' h0
          · intro b _ hb; rw [if_neg (fun hb' => hb (hu2 m b i0 i' hb' h0))]
          · simp
        · push Not at h
          rw [sum_eq_zero fun i _ => by rw [if_neg (h i)]]
          exact mul_nonneg (hσ i') (hβ0 m i')
    _ = ∑ i', σ i' * ‖v i'‖ ^ 2 * ((T.card : ℝ) * ∑ m ∈ T, β m i') := by
        rw [sum_comm, mul_sum]
        refine sum_congr rfl fun i' _ => ?_
        rw [mul_sum, mul_sum, mul_sum]
        refine sum_congr rfl fun m _ => by ring
    _ ≤ ∑ i', σ i' * ‖v i'‖ ^ 2 * C := sum_le_sum fun i' _ =>
        mul_le_mul_of_nonneg_left (hC i') (mul_nonneg (hσ i') (sq_nonneg _))
    _ = C * ∑ i', σ i' * ‖v i'‖ ^ 2 := by rw [mul_sum]; exact sum_congr rfl fun i' _ => by ring
end Formalism.FourierDecayAlt.P.MAx3.R
