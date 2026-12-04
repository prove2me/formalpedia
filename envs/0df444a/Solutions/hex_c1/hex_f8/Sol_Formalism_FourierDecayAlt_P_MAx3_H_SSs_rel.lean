-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.H.SSs_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T12:36:57.992005+00:00
-- url     : https://prove2.me/submissions/989a58c1-a843-47cf-9f78-3ee7cce5f577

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
import Theorems.hex_68.hex_7e.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_memF
import Theorems.hex_28.hex_56.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_cl_comm
import Theorems.hex_53.hex_37.Thm_Formalism_FourierDecayAlt_P_MAx3_H_memF
import Theorems.hex_fe.hex_3f.Thm_Formalism_FourierDecayAlt_P_MAx3_H_cl_comm
import Theorems.hex_53.hex_fe.Thm_Formalism_FourierDecayAlt_P_MAx3_H_levSC
import Theorems.hex_d2.hex_72.Thm_P2M_Formalism_FourierDecayAlt_P_MAx3_H_mem__d94a43a2c343
import Theorems.hex_03.hex_cd.Thm_P2M_Formalism_FourierDecayAlt_P_MAx3_H_mem_b_a8f12abf5748
import Theorems.hex_6d.hex_11.Thm_Formalism_FourierDecayAlt_P_MAx3_H_SSs_comm_SC
import Theorems.hex_2b.hex_8f.Thm_Formalism_FourierDecayAlt_P_MAx3_H_star_fields
import Theorems.hex_8d.hex_2a.Thm_Formalism_FourierDecayAlt_P_MAx3_H_SS_rel
import Theorems.hex_9d.hex_9c.Thm_Formalism_FourierDecayAlt_P_MAx1_hgi
import Theorems.hex_6f.hex_88.Thm_Formalism_FourierDecayAlt_P_RuleGD_m_GGi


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.H
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.R.LevelData Formalism.FourierDecayAlt.P.RuleGD
noncomputable section
variable {P : M.Par} {L : LevelData (A P (DQ P)) P.r} (hL : IsModelLevel P (DQ P) L) (hLaw : (DQ P).Laws P.TT)
include hL hLaw
namespace Formalism.FourierDecayAlt.P.MAx3.H
theorem _root_.solution (i : ℕ) (hi : i ∈ Finset.Icc 1 (P.k - 1)) :
    L.nab * star (SS P (DQ P) i) = star (SS P (DQ P) i) * L.nab + L.ζb * L.GGi * star (SS P (DQ P) i) ∧
    L.nabs * star (SS P (DQ P) i) = star (SS P (DQ P) i) * L.nabs + L.ζ * L.GGi * star (SS P (DQ P) i) := by
  obtain ⟨h1, h2⟩ := SS_rel hL hLaw i hi
  obtain ⟨sn, sns, sz, szb, sgi, -, -⟩ := star_fields hL hLaw
  obtain ⟨-, -, -, -, hz, -, hzb, -, -, hgi⟩ := levSC hL
  have c1 : star (SS P (DQ P) i) * (L.GGi * L.ζb) = L.ζb * L.GGi * star (SS P (DQ P) i) := by
    rw [← mul_assoc, SSs_comm_SC i hgi, mul_assoc, SSs_comm_SC i hzb, ← mul_assoc,
      Formalism.FourierDecayAlt.P.MAx3.H.cl_comm L (memF L (m_GGi L)) (memζb L)]
  have c2 : star (SS P (DQ P) i) * (L.GGi * L.ζ) = L.ζ * L.GGi * star (SS P (DQ P) i) := by
    rw [← mul_assoc, SSs_comm_SC i hgi, mul_assoc, SSs_comm_SC i hz, ← mul_assoc,
      Formalism.FourierDecayAlt.P.MAx3.H.cl_comm L (memF L (m_GGi L)) (memζ L)]
  constructor
  · have := congrArg star h2
    rw [star_mul, star_sub, star_mul, star_mul, star_mul, sns, sz, sgi] at this
    rw [← c1, ← mul_assoc]
    rw [this]; simp only [mul_assoc]; abel
  · have := congrArg star h1
    rw [star_mul, star_sub, star_mul, star_mul, star_mul, sn, szb, sgi] at this
    rw [← c2, ← mul_assoc]
    rw [this]; simp only [mul_assoc]; abel
end Formalism.FourierDecayAlt.P.MAx3.H
