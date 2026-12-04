-- Prove2me | Theorems.hex_2a.hex_da.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_gRegJ_of
-- name    : Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.gRegJ_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:19:42.181374+00:00
-- url     : https://prove2.me/theorems/2ada4a9a-f9ef-5410-a0ee-ca420585b9e7
-- title:
--   Smooth Transfer Regularity: g Reg J of
-- statement:
--   The Smooth Transfer Regularity construction uses the g Reg J of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/JfSmoothBuiltOfLeaves.lean#L88-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/JfSmoothBuiltOfLeaves.lean#L88-L98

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

theorem Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.gRegJ_of (hN : NDiff) (hU : UCap) (hP : GEqsPost) (hC : SmoothOfCoeffs) (hS : GRegScalar) : GRegJ := by sorry
