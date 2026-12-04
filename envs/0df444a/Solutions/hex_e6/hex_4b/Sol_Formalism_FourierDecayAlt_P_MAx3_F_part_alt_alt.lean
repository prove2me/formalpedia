-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.F.part_alt_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T13:23:43.912259+00:00
-- url     : https://prove2.me/submissions/421ccb44-ae85-4ff3-814a-3697365bae77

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
import Theorems.hex_26.hex_0d.Thm_Formalism_FourierDecayAlt_P_MAx3_F_wtc_diag
import Theorems.hex_03.hex_97.Thm_Formalism_FourierDecayAlt_P_MAx3_F_act_diag
import Theorems.hex_27.hex_00.Thm_Formalism_FourierDecayAlt_P_MAx3_F_cs_real
import Theorems.hex_39.hex_75.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_act_diag
import Theorems.hex_80.hex_bf.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_act_diag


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
variable {P : M.Par} {l : ℕ} {L : LevelData (A P (DQ P)) P.r}
namespace Formalism.FourierDecayAlt.P.MAx3.F
theorem _root_.solution (hTT : 0 ≤ P.TT) (hOK : P.OK) (hl1 : 1 ≤ l) (hlk : l ≤ P.k) (hL : IsModelLevel P (DQ P) L)
    (j : M.Ty P → SmQ P.r P.TT) (w : List ℝ) (hcw : M.CutWord P l (wordP w))
    (hc : (ofWord L (startM P (DQ P) l) (wordP w)).c =
      Matrix.diagonal fun e => kap P (DQ P) fun π => cs (M.x0 P l π) (M.qC P) (wordP w) e)
    (e0 : Ix (Fin w.length)) (π0 : M.Ty P) (ω : Qp P.r P.TT) :
    evQ P (actA P (∑ e'', (wt L ^ w.length * (ofWord L (startM P (DQ P) l) (wordP w)).c *
      (ofWord L (startM P (DQ P) l) (wordP w)).F : SlopeTestRemainingChoices (Fin w.length) (A P (DQ P))) e0 e'' *
      uw (sites P (DQ P)) (wordP w) e'') j π0) ω =
      ((((Wq P ω ^ w.length * (cs (M.x0 P l π0) (M.qC P) (wordP w) e0).re) : ℝ)) : ℂ) *
        evQ P (actA P (gRw P (DQ P) L l w e0) j π0) ω := by
  rw [wtc_diag hL w hc, act_diag hTT]
  have hre := cs_real hOK hl1 hlk (wordP w) hcw π0 e0
  push_cast
  rw [hre]
  rfl
end Formalism.FourierDecayAlt.P.MAx3.F
