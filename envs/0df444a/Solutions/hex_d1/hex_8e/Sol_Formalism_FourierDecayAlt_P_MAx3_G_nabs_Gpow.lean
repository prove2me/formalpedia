-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.G.nabs_Gpow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T13:23:26.408145+00:00
-- url     : https://prove2.me/submissions/dd293bf4-e9a9-44c9-b8c0-33a8a6274d17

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
import Theorems.hex_87.hex_af.Thm_Formalism_FourierDecayAlt_P_MAx3_G_ev_Gpow_alt
import Theorems.hex_57.hex_4c.Thm_Formalism_FourierDecayAlt_P_MAx3_G_coordinate_inverse_zeta
import Theorems.hex_96.hex_2b.Thm_Formalism_FourierDecayAlt_P_MAx3_G_inv_zb
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_73.hex_9f.Thm_Formalism_FourierDecayAlt_P_MAx1_multiplierPair_mul
import Theorems.hex_f9.hex_82.Thm_Formalism_FourierDecayAlt_P_MAx1_nabsE_fn
import Theorems.hex_c0.hex_c1.Thm_Formalism_FourierDecayAlt_P_MAx1_smul_fnP
import Theorems.hex_3c.hex_f0.Thm_Formalism_FourierDecayAlt_P_Mx2_multiplierPair_mul
import Theorems.hex_2d.hex_75.Thm_Formalism_FourierDecayAlt_P_Mx2_nabsE_fn
import Theorems.hex_75.hex_44.Thm_Formalism_FourierDecayAlt_P_Mx2_smul_fnP
import Theorems.hex_2b.hex_0c.Thm_Formalism_FourierDecayAlt_P_Mx4_multiplierPair_mul
import Theorems.hex_fd.hex_f4.Thm_Formalism_FourierDecayAlt_P_Mx4_smul_fnP
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.G
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.MAx1.An
noncomputable section
variable (P : M.Par)
variable {P} (hL : (DQ P).Laws P.TT)
include hL
namespace Formalism.FourierDecayAlt.P.MAx3.G
theorem _root_.solution (s a : ℝ) : MAx1.nabsE (DQ P) a P.TT * (DQ P).fnP (GpD P s) (GpD P s) =
    (DQ P).fnP (GpD P s) (GpD P s) * MAx1.nabsE (DQ P) a P.TT -
      algebraMap ℂ (DQ P).Pr (s : ℂ) * ((DQ P).zP * (DQ P).ggiP P.TT * (DQ P).fnP (GpD P s) (GpD P s)) := by
  rw [MAx1.nabsE_fn hL, DAlg.zP, DAlg.ggiP, MAx1.multiplierPair_mul, MAx1.multiplierPair_mul, ← Algebra.smul_def, MAx1.smul_fnP]
  have e1 := ev_Gpow_alt hL s _ (Or.inl rfl)
  have e2 := ev_Gpow_alt hL s _ (Or.inr rfl)
  have hz := coordinate_inverse_zeta hL
  have hzb := inv_zb hL
  congr 2
  · have key : Ring.inverse (coordQ (r := P.r) (TT := P.TT) M.vzb) * eulerQ M.vzb (Gpow P s) = (s : ℂ) • (coordQ M.vz * Ring.inverse (ggQ P.r P.TT) * Gpow P s) := by
      rw [e2]; simp only [Algebra.smul_def]
      linear_combination (algebraMap ℂ _ (s : ℂ) * Gpow P s * coordQ M.vz * Ring.inverse (ggQ P.r P.TT)) * hzb
    exact key
  · have key : Ring.inverse (coordQ (r := P.r) (TT := P.TT) M.vz) * eulerQ M.vz (Gpow P s) = (s : ℂ) • (coordQ M.vzb * Ring.inverse (ggQ P.r P.TT) * Gpow P s) := by
      rw [e1]; simp only [Algebra.smul_def]
      linear_combination (algebraMap ℂ _ (s : ℂ) * Gpow P s * coordQ M.vzb * Ring.inverse (ggQ P.r P.TT)) * hz
    exact key
end Formalism.FourierDecayAlt.P.MAx3.G
