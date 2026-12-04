-- Prove2me | Theorems.hex_35.hex_30.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_PRhoCut_pRhoExists_of_cut
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.PRhoCut.pRhoExists_of_cut
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T02:51:42.584062+00:00
-- url     : https://prove2.me/theorems/3530f410-ca2a-5b00-aca6-4a7ca2ebdbb0
-- title:
--   PRho Cut: p Rho Exists of cut
-- statement:
--   The PRho Cut construction uses the p Rho Exists of cut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAPRhoCut.lean#L58-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAPRhoCut.lean#L58-L60

import Definitions.hex_0e.hex_0f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRho
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_33.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameCompletion
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_83.hex_e6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRhoCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.PRhoCut
open Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA

theorem Formalism.FourierDecayAlt.P.CutMP.JA.PRhoCut.pRhoExists_of_cut (hA : Assembly) (hF : FrameLoc) (hC : CapSmooth) (hO : EigOrth) (hL : Lagrange) :
    PRho.PRhoExists := by sorry
