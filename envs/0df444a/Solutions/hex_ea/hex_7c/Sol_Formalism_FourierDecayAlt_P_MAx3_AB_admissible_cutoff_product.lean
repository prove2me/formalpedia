-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.AB.admissible_cutoff_product
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:59:01.594911+00:00
-- url     : https://prove2.me/submissions/5ca2bc04-7b93-40ab-bb71-55c4e02d38aa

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
import Theorems.hex_7e.hex_0d.Thm_Formalism_FourierDecayAlt_P_MAx3_PG_smoothLog_chi
import Theorems.hex_f8.hex_5f.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_mul
import Theorems.hex_a3.hex_4e.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_mul
import Theorems.hex_a3.hex_a6.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_IsPoly_mul
import Theorems.hex_bb.hex_3b.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_mul
import Theorems.hex_d0.hex_b6.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_L2_zero
import Theorems.hex_4d.hex_be.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_mul
import Theorems.hex_65.hex_8a.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_mul
import Theorems.hex_4f.hex_f2.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_mul
import Theorems.hex_33.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_mul
import Theorems.hex_be.hex_ea.Thm_Formalism_FourierDecayAlt_P_Wd6_EC_mul
import Theorems.hex_0e.hex_cb.Thm_Formalism_FourierDecayAlt_P_cauchy_theta_identity
import Theorems.hex_10.hex_5e.Thm_Formalism_FourierDecayAlt_P_cutoff_theta
import Theorems.hex_79.hex_74.Thm_Formalism_FourierDecayAlt_P_le_thetaRange_proof
import Theorems.hex_c8.hex_0a.Thm_Formalism_FourierDecayAlt_P_le_thetaSmooth_proof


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.AB
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr MeasureTheory
open Formalism.FourierDecayAlt.P.MAx3.Z Formalism.FourierDecayAlt.P.MAx3.AD
open ComplexConjugate
noncomputable section
namespace Formalism.FourierDecayAlt.P.MAx3.AB
theorem _root_.solution (c : LE.Cut) {ε ε₂ σ : ℝ} (hε : 0 < ε) (hε₂ : 0 < ε₂) (hσ : 4 ≤ σ) :
    admitted (fun y => c.sc ε₂ 1 y * LE.th ε σ y) := by
  refine ⟨(PG.smoothLog_chi c ε₂).mul (Formalism.FourierDecayAlt.P.le_thetaSmooth_proof ε σ hε), ⟨ε₂ / 2, by positivity, fun x hx => ?_⟩,
    fun p => ?_⟩
  · show c.χ (x / ε₂) ^ 1 * LE.th ε σ x = 0
    rw [c.zero (x / ε₂) (by rw [div_le_iff₀ hε₂]; linarith), pow_one, zero_mul]
  · obtain ⟨C, hC⟩ := Formalism.FourierDecayAlt.P.cutoff_theta Formalism.FourierDecayAlt.P.cauchy_theta_identity c σ ε hσ hε p
    refine ⟨|C|, fun x hx => ?_⟩
    have h1 := (hC ε₂ x hε₂ hx).1
    have h2 := Formalism.FourierDecayAlt.P.le_thetaRange_proof ε σ x hε (by linarith) hx
    calc |LE.ld p (fun y => c.sc ε₂ 1 y * LE.th ε σ y) x| ≤ C * LE.th ε σ x := h1
      _ ≤ |C| * LE.th ε σ x := mul_le_mul_of_nonneg_right (le_abs_self C) h2.1.le
      _ ≤ |C| * 1 := mul_le_mul_of_nonneg_left h2.2 (abs_nonneg C)
      _ = |C| := mul_one _
end Formalism.FourierDecayAlt.P.MAx3.AB
