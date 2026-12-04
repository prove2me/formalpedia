-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.AD.admissible_mul_rpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T13:11:17.642153+00:00
-- url     : https://prove2.me/submissions/341411fa-b5ef-4b31-87e7-49b00e85e233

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
import Theorems.hex_e4.hex_1c.Thm_Formalism_FourierDecayAlt_P_MAx3_L_ldq_rpow
import Theorems.hex_cf.hex_47.Thm_Formalism_FourierDecayAlt_P_MAx3_AD_ld_vanish
import Theorems.hex_5f.hex_8d.Thm_Formalism_FourierDecayAlt_P_MAx3_AD_ld_mul
import Theorems.hex_d8.hex_41.Thm_P2M_Formalism_FourierDecayAlt_P_MAx3_AD_smoothLog_rpow__d2de3cc89bac
import Theorems.hex_f8.hex_5f.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_mul
import Theorems.hex_a3.hex_4e.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_mul
import Theorems.hex_a3.hex_a6.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPoly_mul
import Theorems.hex_bb.hex_3b.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_mul
import Theorems.hex_4d.hex_be.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_mul
import Theorems.hex_65.hex_8a.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_mul
import Theorems.hex_4f.hex_f2.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_mul
import Theorems.hex_33.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_mul
import Theorems.hex_be.hex_ea.Thm_Formalism_FourierDecayAlt_P_Wd6_EC_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.AD
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.P.MAx1.An Formalism.FourierDecayAlt.P.MAx2.Jet Formalism.FourierDecayAlt.P.MAx3.L
noncomputable section
namespace Formalism.FourierDecayAlt.P.MAx3.AD
theorem _root_.solution {φ : ℝ → ℝ} (hφ : admitted φ) {t : ℝ} (ht : t ≤ 0) : admitted (fun x => φ x * x ^ t) := by
  obtain ⟨hs, ⟨ε, hε, h0⟩, hb⟩ := hφ
  have hsm : LE.SmoothLog (fun x => φ x * x ^ t) := by
    unfold LE.SmoothLog; exact hs.mul (smoothLog_rpow' t)
  have hvan : ∀ x, x ≤ ε → φ x * x ^ t = 0 := fun x hx => by rw [h0 x hx, zero_mul]
  refine ⟨hsm, ⟨ε, hε, hvan⟩, fun q => ?_⟩
  choose C hC using hb
  refine ⟨∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ) * C i * (|t| ^ (q - i) * ε ^ t), fun x hx => ?_⟩
  by_cases hxe : x ≤ ε
  · rw [ld_vanish hsm hε hvan q hx hxe, abs_zero]
    refine Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) ((abs_nonneg _).trans (hC i 1 one_pos)))
      (mul_nonneg (pow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg hε.le _))
  · push Not at hxe
    rw [ld_mul hs (smoothLog_rpow' t)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [ldq_rpow t (q - i) x hx, abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow,
      abs_of_nonneg (Real.rpow_nonneg hx.le _)]
    have h1 := hC i x hx
    have hc0 : 0 ≤ C i := (abs_nonneg _).trans h1
    have h3 : x ^ t ≤ ε ^ t := Real.rpow_le_rpow_of_nonpos hε hxe.le ht
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left h3 (pow_nonneg (abs_nonneg _) _)) (mul_nonneg (pow_nonneg (abs_nonneg _) _)
        (Real.rpow_nonneg hx.le _)) (mul_nonneg (Nat.cast_nonneg _) hc0)
end Formalism.FourierDecayAlt.P.MAx3.AD
