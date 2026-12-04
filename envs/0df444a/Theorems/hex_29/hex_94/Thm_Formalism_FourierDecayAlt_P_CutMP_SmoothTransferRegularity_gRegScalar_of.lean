-- Prove2me | Theorems.hex_29.hex_94.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_gRegScalar_of
-- name    : Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.gRegScalar_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:18:58.315332+00:00
-- url     : https://prove2.me/theorems/29944302-a0ea-53c8-9c2d-84eadf306cc2
-- title:
--   Smooth Transfer Regularity: g Reg Scalar of
-- statement:
--   The Smooth Transfer Regularity construction uses the g Reg Scalar of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/JfSmoothBuiltOfLeaves.lean#L100-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/JfSmoothBuiltOfLeaves.lean#L100-L152

import Definitions.hex_ff.hex_ae.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferSmoothOfRegularity
import Definitions.hex_40.hex_d2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositiveOrbitOpen
import Definitions.hex_71.hex_2c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JfSmoothBuiltOfLeaves
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt NumberField Matrix
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.gRegScalar_of (hK : GChart) (hE : ChartEqs) (hW : ClassToWeak) (hR : EllRegW) (hSym : JfS.SymbolNil)
    (hL : LieSsetSplit) : GRegScalar := by sorry
