-- Prove2me | Theorems.hex_05.hex_5c.Thm_Formalism_FourierDecayAlt_P_MAx3_R_core_term
-- name    : Formalism.FourierDecayAlt.P.MAx3.R.core_term
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T11:53:08.697334+00:00
-- url     : https://prove2.me/theorems/055c930a-b5f8-50ff-ac33-613a875e4004
-- title:
--   R: core term
-- statement:
--   The R construction uses the core term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/IsAdmissibleSplittingCharPairMulTwist.lean#L5659-L5713
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/IsAdmissibleSplittingCharPairMulTwist.lean#L5659-L5713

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
import Theorems.hex_1b.hex_b9.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_lc
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_e6.hex_68.Thm_Formalism_FourierDecayAlt_P_Mx6_lc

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
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.Wd Finset
noncomputable section

theorem Formalism.FourierDecayAlt.P.MAx3.R.core_term (P : M.Par) (lc : ℕ) (πs πt : M.Ty P) (m : ℕ) (hm : m ∈ Icc 1 (P.k - 1))
    (hup : ∀ i ∈ Icc 1 (P.k - 1), M.rho P πt i = M.rho P πs i + if i = m then 1 else 0) (Y : ℝ)
    (hT : P.T * P.T' ≠ 0) (hq : qp P Y ≠ 0) (h0 : Y + M.rho P πs m ≠ 0) (h1 : Y + M.rho P πs m + 1 ≠ 0)
    (hNf : ∏ i ∈ Icc 1 P.k, (Y - (-(1 / 2) - P.u i)) ≠ 0) (hNg : ∏ i ∈ Icc 1 P.k, (Y - (-(1 / 2) - P.u' i)) ≠ 0)
    (hDf : ∏ j ∈ Icc 1 (P.k - 1), (Y - (-M.rho P πs j - 1)) ≠ 0) (hDg : ∏ j ∈ Icc 1 (P.k - 1), (Y - -M.rho P πs j) ≠ 0)
    (hA : 0 ≤ resA (Icc 1 P.k) (Icc 1 (P.k - 1)) (fun i => -(1 / 2) - P.u i) (fun j => -M.rho P πs j - 1) m) :
    M.Nrm P m πs * sx P lc πt Y * sx P lc πs (Y + 1) / (qp P Y * (Y + M.rho P πs m + 1) ^ 4) ≤
      resA (Icc 1 P.k) (Icc 1 (P.k - 1)) (fun i => -(1 / 2) - P.u i) (fun j => -M.rho P πs j - 1) m *
        |ratF (Icc 1 P.k) (Icc 1 (P.k - 1)) (fun i => -(1 / 2) - P.u' i) (fun j => -M.rho P πs j) (-M.rho P πs m - 1)| /
        (|ratF (Icc 1 P.k) (Icc 1 (P.k - 1)) (fun i => -(1 / 2) - P.u i) (fun j => -M.rho P πs j - 1) Y| *
          |ratF (Icc 1 P.k) (Icc 1 (P.k - 1)) (fun i => -(1 / 2) - P.u' i) (fun j => -M.rho P πs j) Y| *
          |Y - (-M.rho P πs m - 1)| ^ 3 * |Y - -M.rho P πs m|) := by sorry
