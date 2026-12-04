-- Prove2me | Theorems.hex_01.hex_28.Thm_Formalism_FourierDecayAlt_P_slice_integral_cutoff
-- name    : Formalism.FourierDecayAlt.P.slice_integral_cutoff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T00:14:29.037615+00:00
-- url     : https://prove2.me/theorems/01287f51-1b5e-5b0b-a5d8-b6cf3d5a2dca
-- title:
--   P: slice integral cutoff
-- statement:
--   The P construction uses the slice integral cutoff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SliceIntegralCutoff.lean#L205-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SliceIntegralCutoff.lean#L205-L219

import Definitions.hex_df.hex_ef.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SliceIntCut
import Definitions.hex_17.hex_31.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplySub
import Definitions.hex_a9.hex_c7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SliceIntegralCutoff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt

theorem Formalism.FourierDecayAlt.P.slice_integral_cutoff : Formalism.FourierDecayAlt.P.FormNormSumIdentities.SliceIntCut := by sorry
