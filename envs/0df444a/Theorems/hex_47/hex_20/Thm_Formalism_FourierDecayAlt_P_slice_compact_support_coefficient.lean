-- Prove2me | Theorems.hex_47.hex_20.Thm_Formalism_FourierDecayAlt_P_slice_compact_support_coefficient
-- name    : Formalism.FourierDecayAlt.P.slice_compact_support_coefficient
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T15:34:11.930447+00:00
-- url     : https://prove2.me/theorems/4720c4f2-a233-5ab3-8ffd-6f71319005fb
-- title:
--   P: slice compact support coefficient
-- statement:
--   The P construction uses the slice compact support coefficient property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SliceCompactSupportCoefficient.lean#L268-L274
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SliceCompactSupportCoefficient.lean#L268-L274

import Definitions.hex_1b.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyZeroNear
import Definitions.hex_47.hex_62.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SliceCompactSupportCoefficient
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

theorem Formalism.FourierDecayAlt.P.slice_compact_support_coefficient : Formalism.FourierDecayAlt.KB.SliceCpt := by sorry
