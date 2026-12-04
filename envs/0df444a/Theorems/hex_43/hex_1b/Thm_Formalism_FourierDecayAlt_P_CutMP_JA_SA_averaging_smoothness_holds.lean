-- Prove2me | Theorems.hex_43.hex_1b.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SA_averaging_smoothness_holds
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.SA.averaging_smoothness_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:32:35.503236+00:00
-- url     : https://prove2.me/theorems/431bd2c0-eb80-5e43-b50d-6183423ed1cd
-- title:
--   SA: averaging smoothness holds
-- statement:
--   The SA construction uses the averaging smoothness holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASAPairLACSmooth.lean#L172-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASAPairLACSmooth.lean#L172-L172

import Definitions.hex_f6.hex_95.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASAPairLACCut
import Definitions.hex_3d.hex_90.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASAPairLACProper
import Definitions.hex_af.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LUFactorOrbitBounds
import Definitions.hex_40.hex_d2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositiveOrbitOpen
import Definitions.hex_f1.hex_d2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeylCellConjTransposeMulApply
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Definitions.hex_83.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PhiBoundPartsOfRadicalParametrisation
import Definitions.hex_06.hex_ea.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASAPairLACSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology Matrix
open Formalism.FourierDecayAlt
open Formalism.REAL Formalism.QuantumDeterminants
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SA
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section

theorem Formalism.FourierDecayAlt.P.CutMP.JA.SA.averaging_smoothness_holds : ACSmooth := by sorry
