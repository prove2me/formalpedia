-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.F.freeOf2_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T12:11:33.385875+00:00
-- url     : https://prove2.me/submissions/8c8c4248-872e-444b-93ec-97565508e38a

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
import Theorems.hex_d1.hex_a3.Thm_Formalism_FourierDecayAlt_P_MAx3_F_free_mul
import Theorems.hex_a9.hex_1c.Thm_Formalism_FourierDecayAlt_P_MAx3_F_free_add
import Theorems.hex_21.hex_05.Thm_Formalism_FourierDecayAlt_P_Fr10_free_add
import Theorems.hex_7c.hex_10.Thm_Formalism_FourierDecayAlt_P_Fr10_free_mul
import Theorems.hex_63.hex_36.Thm_Formalism_FourierDecayAlt_P_Fr4_free_add
import Theorems.hex_ff.hex_38.Thm_Formalism_FourierDecayAlt_P_Fr4_free_mul
import Theorems.hex_45.hex_50.Thm_Formalism_FourierDecayAlt_P_Fr5_free_add
import Theorems.hex_38.hex_1d.Thm_Formalism_FourierDecayAlt_P_Fr5_free_mul
import Theorems.hex_69.hex_39.Thm_Formalism_FourierDecayAlt_P_Fr7_free_add
import Theorems.hex_cb.hex_73.Thm_Formalism_FourierDecayAlt_P_Fr7_free_mul
import Theorems.hex_d8.hex_4d.Thm_Formalism_FourierDecayAlt_P_Fr8_free_add
import Theorems.hex_f3.hex_76.Thm_Formalism_FourierDecayAlt_P_Fr8_free_mul
import Theorems.hex_1f.hex_25.Thm_Formalism_FourierDecayAlt_P_Fr9_free_add
import Theorems.hex_40.hex_63.Thm_Formalism_FourierDecayAlt_P_Wd10_free_add
import Theorems.hex_22.hex_e1.Thm_Formalism_FourierDecayAlt_P_Wd10_free_mul
import Theorems.hex_b3.hex_e3.Thm_Formalism_FourierDecayAlt_P_Wd11_free_mul
import Theorems.hex_e2.hex_9d.Thm_Formalism_FourierDecayAlt_P_Wd5_free_mul
import Theorems.hex_84.hex_76.Thm_Formalism_FourierDecayAlt_P_Wd7_free_add
import Theorems.hex_27.hex_ea.Thm_Formalism_FourierDecayAlt_P_Wd7_free_mul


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
set_option maxHeartbeats 1000000
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.F
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.MA Formalism.YangianSpanCharacter.T Matrix
noncomputable section
local notation "sn" => Fin.snoc (α := fun _ => Fin 2)
variable {A : Type} [Ring A] {N : ℕ}
namespace Formalism.FourierDecayAlt.P.MAx3.F
theorem _root_.solution {a : Fin (N + 1)} {M M' : M2 (SlopeTestRemainingChoices (Fin (N + 1)) A)} (h : FreeOf2 a M) (h' : FreeOf2 a M') :
    FreeOf2 a (M * M') := by
  intro i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  exact free_add (free_mul (h i 0) (h' 0 j)) (free_mul (h i 1) (h' 1 j))
end Formalism.FourierDecayAlt.P.MAx3.F
