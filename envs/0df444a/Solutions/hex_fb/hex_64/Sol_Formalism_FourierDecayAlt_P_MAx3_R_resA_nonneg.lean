-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.R.resA_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T12:22:57.424436+00:00
-- url     : https://prove2.me/submissions/864cd91a-395e-4e77-adbe-13872d67c662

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
import Theorems.hex_b5.hex_02.Thm_Formalism_FourierDecayAlt_P_MAx3_R_prod_neg_flip
import Theorems.hex_63.hex_71.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_succ
import Theorems.hex_d0.hex_b6.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_zero
import Theorems.hex_6b.hex_ce.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_succ
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext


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
theorem _root_.solution (k : ℕ) (hk : 1 ≤ k) (a b : ℕ → ℝ)
    (hab : ∀ j ∈ Icc 1 (k - 1), a j ≤ b j ∧ b j ≤ a (j + 1))
    (hbinc : ∀ i ∈ Icc 1 (k - 1), ∀ j ∈ Icc 1 (k - 1), i < j → b i < b j)
    (j : ℕ) (hj : j ∈ Icc 1 (k - 1)) : 0 ≤ resA (Icc 1 k) (Icc 1 (k - 1)) a b j := by
  have hj' := mem_Icc.1 hj

  have hmono : ∀ n, ∀ i, 1 ≤ i → i + n ≤ k → a i ≤ a (i + n) := by
    intro n
    induction n with
    | zero => intro i _ _; simp
    | succ n ih =>
      intro i hi hin
      have h1 := ih i hi (by omega)
      have h2 := hab (i + n) (by simp [mem_Icc]; omega)
      rw [show i + (n + 1) = i + n + 1 by ring]; linarith [h2.1, h2.2]
  have hle : ∀ i i', 1 ≤ i → i ≤ i' → i' ≤ k → a i ≤ a i' := fun i i' h1 h2 h3 => by
    have := hmono (i' - i) i h1 (by omega); rwa [Nat.add_sub_cancel' h2] at this
  unfold resA
  rw [← prod_filter_mul_prod_filter_not (Icc 1 k) (fun i => i ≤ j),
    ← prod_filter_mul_prod_filter_not ((Icc 1 (k - 1)).erase j) (fun m => m < j)]
  set N1 := ∏ i ∈ (Icc 1 k).filter (fun i => i ≤ j), (b j - a i)
  rw [prod_neg_flip ((Icc 1 k).filter (fun i => ¬ i ≤ j)) a (b j),
    prod_neg_flip (((Icc 1 (k - 1)).erase j).filter (fun m => ¬ m < j)) b (b j)]
  have hc1 : ((Icc 1 k).filter (fun i => ¬ i ≤ j)).card = k - j := by
    have : (Icc 1 k).filter (fun i => ¬ i ≤ j) = Ioc j k := by ext i; simp [mem_Ioc]; omega
    rw [this, Nat.card_Ioc]
  have hc2 : (((Icc 1 (k - 1)).erase j).filter (fun m => ¬ m < j)).card = k - 1 - j := by
    have : ((Icc 1 (k - 1)).erase j).filter (fun m => ¬ m < j) = Ioc j (k - 1) := by ext i; simp [mem_Ioc]; omega
    rw [this, Nat.card_Ioc]
  rw [hc1, hc2]
  have hN1 : 0 ≤ N1 := prod_nonneg fun i hi => by
    have := mem_filter.1 hi; have h := mem_Icc.1 this.1
    have := hle i j h.1 this.2 (by omega); linarith [(hab j hj).1]
  have hN2 : 0 ≤ ∏ i ∈ (Icc 1 k).filter (fun i => ¬ i ≤ j), (a i - b j) := prod_nonneg fun i hi => by
    have := mem_filter.1 hi; have h := mem_Icc.1 this.1
    have := hle (j + 1) i (by omega) (by omega) h.2; linarith [(hab j hj).2]
  have hP1 : 0 < ∏ m ∈ ((Icc 1 (k - 1)).erase j).filter (fun m => m < j), (b j - b m) := prod_pos fun m hm => by
    have h := mem_filter.1 hm; have h2 := mem_erase.1 h.1
    have := hbinc m h2.2 j hj h.2; linarith
  have hP2 : 0 < ∏ m ∈ ((Icc 1 (k - 1)).erase j).filter (fun m => ¬ m < j), (b m - b j) := prod_pos fun m hm => by
    have h := mem_filter.1 hm; have h2 := mem_erase.1 h.1
    have := hbinc j hj m h2.2 (by omega); linarith
  have hpow : ((-1 : ℝ) ^ (k - j)) = -((-1) ^ (k - 1 - j)) := by
    rw [show k - j = k - 1 - j + 1 by omega, pow_succ]; ring
  rw [hpow]
  have hsq : ((-1 : ℝ) ^ (k - 1 - j)) * ((-1) ^ (k - 1 - j)) = 1 := by
    rw [← mul_pow]; norm_num
  have e : -(N1 * (-((-1 : ℝ) ^ (k - 1 - j)) * ∏ i ∈ (Icc 1 k).filter (fun i => ¬ i ≤ j), (a i - b j))) /
      ((∏ m ∈ ((Icc 1 (k - 1)).erase j).filter (fun m => m < j), (b j - b m)) *
        ((-1) ^ (k - 1 - j) * ∏ m ∈ ((Icc 1 (k - 1)).erase j).filter (fun m => ¬ m < j), (b m - b j))) =
      (N1 * ∏ i ∈ (Icc 1 k).filter (fun i => ¬ i ≤ j), (a i - b j)) /
      ((∏ m ∈ ((Icc 1 (k - 1)).erase j).filter (fun m => m < j), (b j - b m)) *
        ∏ m ∈ ((Icc 1 (k - 1)).erase j).filter (fun m => ¬ m < j), (b m - b j)) := by
    have hσ : ((-1 : ℝ) ^ (k - 1 - j)) ≠ 0 := pow_ne_zero _ (by norm_num)
    field_simp
  rw [e]
  positivity
end Formalism.FourierDecayAlt.P.MAx3.R
