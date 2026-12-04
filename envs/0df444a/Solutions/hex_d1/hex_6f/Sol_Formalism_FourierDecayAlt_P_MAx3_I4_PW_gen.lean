-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.I4.PW_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T14:01:46.414155+00:00
-- url     : https://prove2.me/submissions/00589d92-6a0e-4531-92d1-dedd0f34e6b0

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
import Theorems.hex_fa.hex_a4.Thm_Formalism_FourierDecayAlt_P_MAx3_H_starSSn_eq
import Theorems.hex_16.hex_69.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_PW_mul
import Theorems.hex_64.hex_c8.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_PW_kap
import Theorems.hex_75.hex_a8.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_PW_SS
import Theorems.hex_89.hex_f4.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_PW_starSS
import Theorems.hex_8d.hex_1e.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_PW_DDbi
import Theorems.hex_71.hex_d4.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_PW_DbDi
import Theorems.hex_80.hex_b8.Thm_P2M_Formalism_FourierDecayAlt_P_MAx3_I4_PW__i_b4d3fe64c8ab
import Theorems.hex_77.hex_09.Thm_P2M_Formalism_FourierDecayAlt_P_MAx3_I4_PW__bi_9dca1f0d1474
import Theorems.hex_e2.hex_be.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_PW_DrbDri
import Theorems.hex_f5.hex_f0.Thm_Formalism_FourierDecayAlt_P_MAx3_I4_PW_DrDrbi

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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.I4
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.MAx3.H Formalism.FourierDecayAlt.P.MAx1.An
open scoped ComplexConjugate
noncomputable section
variable {P : M.Par}
variable (hTTp : 0 < P.TT) {L : LevelData (A P (DQ P)) P.r} (hL : IsModelLevel P (DQ P) L)
  (hLaw : (DQ P).Laws P.TT)
include hTTp hL
include hLaw
namespace Formalism.FourierDecayAlt.P.MAx3.I4
theorem _root_.solution {b : A P (DQ P)} (hb : b ∈ bddSet P L) : ∃ C, PW b C := by
  rcases hb with (((hb | ⟨f, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩)
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hb
    rcases hb with rfl | rfl | rfl | rfl
    · exact ⟨_, PW_ζi hTTp hL⟩
    · exact ⟨_, PW_ζbi hTTp hL⟩
    · exact ⟨_, PW_DDbi hTTp hL⟩
    · exact ⟨_, PW_DbDi hTTp hL⟩
  · exact ⟨_, PW_kap f⟩
  · obtain ⟨C, hC⟩ := PW_SS (P := P) i
    exact ⟨_, PW_mul (PW_DrbDri hTTp hL) hC⟩
  · obtain ⟨C, hC⟩ := PW_starSS (P := P) i
    show ∃ C, PW (star (L.Drb * L.Dri * SS P (DQ P) i)) C
    rw [starSSn_eq hL hLaw]
    exact ⟨_, PW_mul hC (PW_DrDrbi hTTp hL)⟩
end Formalism.FourierDecayAlt.P.MAx3.I4
