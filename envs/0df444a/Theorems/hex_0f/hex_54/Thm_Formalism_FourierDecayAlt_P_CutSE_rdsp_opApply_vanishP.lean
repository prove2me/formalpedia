-- Prove2me | Theorems.hex_0f.hex_54.Thm_Formalism_FourierDecayAlt_P_CutSE_rdsp_opApply_vanishP
-- name    : Formalism.FourierDecayAlt.P.CutSE.rdsp_opApply_vanishP
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T14:56:18.785498+00:00
-- url     : https://prove2.me/theorems/0f5417d3-89de-58f1-841c-8b3e329ebc25
-- title:
--   Cut SE: rdsp op Apply vanish P
-- statement:
--   The Cut SE construction uses the rdsp op Apply vanish P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDSPOp.lean#L40-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSERDSPOp.lean#L40-L59

import Definitions.hex_d5.hex_1b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSPJFMem
import Definitions.hex_50.hex_4a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJALocToolsTheta
import Definitions.hex_60.hex_19.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAFFStableAdjComm
import Definitions.hex_8c.hex_19.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAFFStableAdjCont
import Definitions.hex_f4.hex_3c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASAPairLJCommC
import Definitions.hex_14.hex_06.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ThetaCompactSupport
import Definitions.hex_60.hex_0b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SlicesFiniteRegularityBuilt
import Definitions.hex_f1.hex_79.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSPOp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
variable [FiniteDimensional ℂ Wq]

theorem Formalism.FourierDecayAlt.P.CutSE.rdsp_opApply_vanishP (Θ : B.DiffOp k r Wp Wq) (F : B.Mat k r → (Wq →L[ℂ] Wp)) :
    ∀ g, g ∉ tsupport F → B.opApply Θ F g = 0 := by sorry
