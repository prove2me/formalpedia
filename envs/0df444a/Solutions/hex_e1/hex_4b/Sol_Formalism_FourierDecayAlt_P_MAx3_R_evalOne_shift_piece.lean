-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.R.evalOne_shift_piece
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T12:36:57.981645+00:00
-- url     : https://prove2.me/submissions/ec5563e5-7acf-4b44-8cf4-79de58b10ff5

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
import Theorems.hex_0e.hex_9c.Thm_Formalism_FourierDecayAlt_P_MAx3_R_evalOne_zero
import Theorems.hex_1f.hex_5d.Thm_Formalism_FourierDecayAlt_P_MAx3_R_evalOne_algebraMap_alt
import Theorems.hex_ca.hex_c5.Thm_Formalism_FourierDecayAlt_P_MAx3_R_evalOne_algebraMap_mul
import Theorems.hex_4a.hex_d8.Thm_Formalism_FourierDecayAlt_P_MAx3_R_kap_eq
import Theorems.hex_7d.hex_ac.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_kap_eq
import Theorems.hex_6a.hex_41.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_kap_eq
import Theorems.hex_79.hex_c9.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_kap_eq
import Theorems.hex_1e.hex_78.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_kap_eq
import Theorems.hex_7e.hex_a7.Thm_Formalism_FourierDecayAlt_P_MAx1_kap_eq
import Theorems.hex_63.hex_f6.Thm_Formalism_FourierDecayAlt_P_Mx4_kap_eq
import Theorems.hex_04.hex_51.Thm_Formalism_FourierDecayAlt_P_Mx5_kap_eq
import Theorems.hex_80.hex_3b.Thm_Formalism_FourierDecayAlt_P_Mx6_kap_eq
import Theorems.hex_5d.hex_d3.Thm_Formalism_FourierDecayAlt_P_Mx7_kap_eq
import Theorems.hex_58.hex_0e.Thm_Formalism_FourierDecayAlt_P_Mx8_kap_eq
import Theorems.hex_ae.hex_5b.Thm_Formalism_FourierDecayAlt_P_Wd10_kap_eq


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
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.Wd
noncomputable section
variable (P : M.Par)
namespace Formalism.FourierDecayAlt.P.MAx3.R
theorem _root_.solution (l' : ℕ) (π0 : M.Ty P) (π π' : M.Ty P) (q) :
    ev1 P ((zA P (DQ P) * zbiA P (DQ P) * (kap P (DQ P) (fun π => if π = π0 then 1 else 0) * SS P (DQ P) l')) π π') q =
      evQ P ((DQ P).x M.vz) q * evQ P ((DQ P).inv ((DQ P).x M.vzb)) q * (if π = π0 then 1 else 0) *
        (if M.Up P l' π' π then ((Real.sqrt (M.Nrm P l' π') : ℝ) : ℂ) else 0) := by
  have e1 : (zA P (DQ P) * zbiA P (DQ P) * (kap P (DQ P) (fun π => if π = π0 then 1 else 0) * SS P (DQ P) l')) π π' =
      (DQ P).zP * ((DQ P).zbiP * (algebraMap ℂ (DQ P).Pr (if π = π0 then 1 else 0) * SS P (DQ P) l' π π')) := by
    simp only [zA, zbiA, sc, kap_eq, Matrix.scalar_apply, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul,
      mul_assoc]
  rw [e1]
  show evQ P ((DQ P).x M.vz) q * (evQ P ((DQ P).inv ((DQ P).x M.vzb)) q *
    ev1 P (algebraMap ℂ (DQ P).Pr (if π = π0 then 1 else 0) * SS P (DQ P) l' π π') q) = _
  rw [evalOne_algebraMap_mul]
  simp only [SS, Matrix.of_apply]
  split_ifs <;> simp [evalOne_algebraMap_alt, evalOne_zero] <;> ring
end Formalism.FourierDecayAlt.P.MAx3.R
