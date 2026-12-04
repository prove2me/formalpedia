-- Prove2me | Theorems.hex_18.hex_b8.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_smooth_on_levels_holds
-- name    : Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.smooth_on_levels_holds
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:27:22.510769+00:00
-- url     : https://prove2.me/theorems/18b885a6-0c11-51c7-ba87-751864f9ba08
-- title:
--   Smooth Transfer Regularity: smooth on levels holds
-- statement:
--   The Smooth Transfer Regularity construction uses the smooth on levels holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/WordFamilySymbolHolds.lean#L51-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/WordFamilySymbolHolds.lean#L51-L55

import Definitions.hex_c4.hex_c6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpCapLOfOf
import Definitions.hex_52.hex_29.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordFamilySymbolHolds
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

theorem Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.smooth_on_levels_holds : CkLevOn := by sorry
