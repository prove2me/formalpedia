-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.F.commute_io
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T12:11:07.077917+00:00
-- url     : https://prove2.me/submissions/e411e4be-bb10-4dce-a67f-6467afe4f7d0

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
import Theorems.hex_db.hex_d4.Thm_Formalism_FourierDecayAlt_P_MAx3_F_mem_Cz
import Theorems.hex_b8.hex_31.Thm_Formalism_FourierDecayAlt_P_MAx3_F_io_mul_apply
import Theorems.hex_b7.hex_7e.Thm_Formalism_FourierDecayAlt_P_MAx3_F_mul_io_apply
import Theorems.hex_8f.hex_3a.Thm_Formalism_FourierDecayAlt_P_MAx2_Jet_diag_mem
import Theorems.hex_72.hex_ca.Thm_Formalism_FourierDecayAlt_P_MAx2_Jet_matrix_two_mem_sub
import Theorems.hex_67.hex_df.Thm_Formalism_FourierDecayAlt_P_MAx2_Jet_mem_matSub
import Theorems.hex_27.hex_00.Thm_Formalism_FourierDecayAlt_P_MAx2_Jet_scalar_mem
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_ac.hex_17.Thm_Formalism_FourierDecayAlt_P_Wd7_io_mul_apply
import Theorems.hex_72.hex_cc.Thm_Formalism_FourierDecayAlt_P_Wd7_mul_io_apply
import Theorems.hex_a9.hex_91.Thm_Formalism_FourierDecayAlt_P_Wd8_io_mul_apply
import Theorems.hex_48.hex_ad.Thm_Formalism_FourierDecayAlt_P_Wd8_mul_io_apply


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.F
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.MA Formalism.YangianSpanCharacter.T
open Formalism.FourierDecayAlt.P.MAx2.Jet (matSub mem_matSub diag_mem scalar_mem matrix_two_mem_sub)
noncomputable section
variable {P : M.Par} {D : DAlg P.r} {L : LevelData (A P D) P.r} {S : Type} [Fintype S] [DecidableEq S]
namespace Formalism.FourierDecayAlt.P.MAx3.F
theorem _root_.solution {M : SlopeTestRemainingChoices S (A P D)} (hM : M ∈ CA P D L S) {x : A P D} (hx : x ∈ Algebra.adjoin ℂ (sgen P D L)) :
    Commute M (io x) := by
  refine Matrix.ext fun E E' => ?_
  rw [mul_io_apply, io_mul_apply]
  have h : Commute (M E E') x := Algebra.commute_of_mem_adjoin_of_forall_mem_commute hx fun y hy =>
    (((mem_Cz P D L).1 (hM E E')) y hy).symm
  exact h.eq
end Formalism.FourierDecayAlt.P.MAx3.F
