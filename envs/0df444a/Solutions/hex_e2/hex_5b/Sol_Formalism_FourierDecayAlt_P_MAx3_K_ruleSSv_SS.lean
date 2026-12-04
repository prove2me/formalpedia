-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.K.ruleSSv_SS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T13:23:19.241078+00:00
-- url     : https://prove2.me/submissions/5413046a-f62d-465e-a781-54a24f0560e9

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
import Theorems.hex_5d.hex_70.Thm_Formalism_FourierDecayAlt_P_MAx3_H_SS_comm_SC
import Theorems.hex_66.hex_73.Thm_Formalism_FourierDecayAlt_P_MAx3_H_fnsSC
import Theorems.hex_c1.hex_86.Thm_Formalism_FourierDecayAlt_P_MAx3_H_pSC
import Theorems.hex_8d.hex_2a.Thm_Formalism_FourierDecayAlt_P_MAx3_H_SS_rel
import Theorems.hex_71.hex_f2.Thm_Formalism_FourierDecayAlt_P_intertwinerConjugation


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.K
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.R.LevelData Formalism.FourierDecayAlt.P.RuleGD Formalism.FourierDecayAlt.P.MAx3.H
noncomputable section
variable {P : M.Par} {L : LevelData (A P (DQ P)) P.r} (hL : IsModelLevel P (DQ P) L) (hLaw : (DQ P).Laws P.TT)
include hL
include hLaw
namespace Formalism.FourierDecayAlt.P.MAx3.K
theorem _root_.solution (i : ℕ) (hi : i ∈ Finset.Icc 1 (P.k - 1)) (Y : ℂ) :
    L.Ahatv Y * (L.Drb * L.Dri * SS P (DQ P) i) = (L.Drb * L.Dri * SS P (DQ P) i) * L.Ahatv (Y - 1) ∧
    L.R0v Y * (L.Drb * L.Dri * SS P (DQ P) i) = (L.Drb * L.Dri * SS P (DQ P) i) * L.R0v (Y - 1) := by
  obtain ⟨h1, h2⟩ := SS_rel hL hLaw i hi
  have hf : ∀ x ∈ L.fns, x * SS P (DQ P) i = SS P (DQ P) i * x := fun x hx => (SS_comm_SC P i (fnsSC hL x hx)).symm
  have h := Formalism.FourierDecayAlt.P.intertwinerConjugation _ P.r L (SS P (DQ P) i) 0 hf (fun l => (SS_comm_SC P i (pSC hL l).1).symm)
    (fun l => (SS_comm_SC P i (pSC hL l).2).symm) h1 h2 (fun x _ => by simp) (fun l => by simp) (fun l => by simp)
    (by simp) (by simp) Y
  exact ⟨h.2.2.1, h.2.2.2.1⟩
end Formalism.FourierDecayAlt.P.MAx3.K
