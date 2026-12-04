-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.R.core_SS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T13:47:24.859708+00:00
-- url     : https://prove2.me/submissions/a6b7bf42-a2a3-43d4-8b87-6f7445954ff5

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
import Theorems.hex_fb.hex_64.Thm_Formalism_FourierDecayAlt_P_MAx3_R_resA_nonneg
import Theorems.hex_0e.hex_66.Thm_Formalism_FourierDecayAlt_P_MAx3_R_Side_dist_a
import Theorems.hex_ee.hex_8f.Thm_Formalism_FourierDecayAlt_P_MAx3_R_Side_dist_b
import Theorems.hex_45.hex_93.Thm_Formalism_FourierDecayAlt_P_MAx3_R_Side_deriv_bounds
import Theorems.hex_0b.hex_c3.Thm_Formalism_FourierDecayAlt_P_MAx3_R_Side_resA_nonneg
import Theorems.hex_0c.hex_a1.Thm_Formalism_FourierDecayAlt_P_MAx3_R_ratF_ne
import Theorems.hex_52.hex_88.Thm_Formalism_FourierDecayAlt_P_MAx3_R_g_far
import Theorems.hex_60.hex_eb.Thm_Formalism_FourierDecayAlt_P_MAx3_R_term_bound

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
variable {k l : ℕ} {af bf ag bg : ℕ → ℝ} {α β : ℝ}
namespace Formalism.FourierDecayAlt.P.MAx3.R
theorem _root_.solution (hk : 1 ≤ k) (hl1 : 1 ≤ l) (hlk : l ≤ k) (hI6 : 6 ≤ β - α) (hf : Side k l af bf α β)
    (hg : Side k l ag bg α β) (hsh : ∀ j, bg j = bf j + 1) (T : ℝ)
    (hT1 : α + (β - α) / 3 ≤ T) (hT2 : T ≤ β - (β - α) / 3) (V : Finset ℕ) (hV : V ⊆ Icc 1 (k - 1))
    (hsep : ∀ m ∈ V, ∀ j ∈ Icc 1 (k - 1), 1 ≤ |bf m - bg j|) :
    ∑ m ∈ V, resA (Icc 1 k) (Icc 1 (k - 1)) af bf m * |ratF (Icc 1 k) (Icc 1 (k - 1)) ag bg (bf m)| /
      (|ratF (Icc 1 k) (Icc 1 (k - 1)) af bf T| * |ratF (Icc 1 k) (Icc 1 (k - 1)) ag bg T| * |T - bf m| ^ 3 *
        |T - bg m|) ≤ 132 / (β - α) ^ 2 := by
  have hαβ : α < β := by linarith
  have hI : 0 < β - α := by linarith
  have hfa : ∀ i ∈ Icc 1 k, T ≠ af i := fun i hi e => by
    have := hf.dist_a hl1 hlk hαβ T hT1 hT2 i hi; rw [e, sub_self, abs_zero] at this; linarith
  have hfb : ∀ j ∈ Icc 1 (k - 1), T ≠ bf j := fun j hj e => by
    have := hf.dist_b hl1 hlk hαβ T hT1 hT2 j hj; rw [e, sub_self, abs_zero] at this; linarith
  have hga : ∀ i ∈ Icc 1 k, T ≠ ag i := fun i hi e => by
    have := hg.dist_a hl1 hlk hαβ T hT1 hT2 i hi; rw [e, sub_self, abs_zero] at this; linarith
  have hgb : ∀ j ∈ Icc 1 (k - 1), T ≠ bg j := fun j hj e => by
    have := hg.dist_b hl1 hlk hαβ T hT1 hT2 j hj; rw [e, sub_self, abs_zero] at this; linarith
  set F := |ratF (Icc 1 k) (Icc 1 (k - 1)) af bf T| with hFdef
  set G := |ratF (Icc 1 k) (Icc 1 (k - 1)) ag bg T| with hGdef
  have hF : 0 < F := abs_pos.2 (ratF_ne _ _ _ _ T hfa hfb)
  have hG : 0 < G := abs_pos.2 (ratF_ne _ _ _ _ T hga hgb)
  have hterm : ∀ m ∈ V, resA (Icc 1 k) (Icc 1 (k - 1)) af bf m * |ratF (Icc 1 k) (Icc 1 (k - 1)) ag bg (bf m)| /
      (F * G * |T - bf m| ^ 3 * |T - bg m|) ≤
        22 / ((β - α) * F) * (resA (Icc 1 k) (Icc 1 (k - 1)) af bf m / (T - bf m) ^ 2) := by
    intro m hm
    have hmt := hV hm
    have hd := hf.dist_b hl1 hlk hαβ T hT1 hT2 m hmt
    have hfar := g_far hk hl1 hlk hαβ hg T (bf m) hT1 hT2 (hsep m hm)
    rw [abs_sub_comm (bf m) T] at hfar
    have he : |T - bf m| / 2 ≤ |T - bg m| := by
      rw [hsh m]
      have : |T - bf m| - 1 ≤ |T - (bf m + 1)| := by
        have := abs_sub_abs_le_abs_sub (T - bf m) (T - (bf m + 1))
        have e1 : T - bf m - (T - (bf m + 1)) = 1 := by ring
        rw [e1, abs_one] at this; linarith
      linarith
    have h := term_bound (resA (Icc 1 k) (Icc 1 (k - 1)) af bf m) |ratF (Icc 1 k) (Icc 1 (k - 1)) ag bg (bf m)| F G
      |T - bf m| |T - bg m| (β - α) (hf.resA_nonneg hk m hmt) hF hG hI (by linarith) (by linarith) he hfar (abs_nonneg _)
    rwa [sq_abs] at h
  calc ∑ m ∈ V, resA (Icc 1 k) (Icc 1 (k - 1)) af bf m * |ratF (Icc 1 k) (Icc 1 (k - 1)) ag bg (bf m)| /
        (F * G * |T - bf m| ^ 3 * |T - bg m|)
      ≤ ∑ m ∈ V, 22 / ((β - α) * F) * (resA (Icc 1 k) (Icc 1 (k - 1)) af bf m / (T - bf m) ^ 2) := sum_le_sum hterm
    _ = 22 / ((β - α) * F) * ∑ m ∈ V, resA (Icc 1 k) (Icc 1 (k - 1)) af bf m / (T - bf m) ^ 2 := by rw [mul_sum]
    _ ≤ 22 / ((β - α) * F) * ∑ m ∈ Icc 1 (k - 1), resA (Icc 1 k) (Icc 1 (k - 1)) af bf m / (T - bf m) ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact sum_le_sum_of_subset_of_nonneg hV fun j hj _ => div_nonneg (hf.resA_nonneg hk j hj) (sq_nonneg _)
    _ ≤ 22 / ((β - α) * F) * (6 / (β - α) * F) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have := hf.deriv_bounds hl1 hlk hαβ T hT1 hT2
        linarith
    _ = 132 / (β - α) ^ 2 := by field_simp; ring
end Formalism.FourierDecayAlt.P.MAx3.R
