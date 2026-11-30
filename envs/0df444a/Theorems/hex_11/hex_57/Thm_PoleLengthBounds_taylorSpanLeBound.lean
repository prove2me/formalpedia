-- Prove2me | Theorems.hex_11.hex_57.Thm_PoleLengthBounds_taylorSpanLeBound
-- name    : PoleLengthBounds.taylorSpanLeBound
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:07:35.255787+00:00
-- url     : https://prove2.me/theorems/115708d4-f8c3-50c3-ac88-19bd40d8e4ab
-- title:
--   Pole Length Bounds: taylor Span Le Bound
-- statement:
--   The Pole Length Bounds construction uses the taylor Span Le Bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BaseLengthBound/TaylorSpanLeBound.lean#L9-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BaseLengthBound/TaylorSpanLeBound.lean#L9-L15

import Definitions.hex_50.hex_35.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_TaylorSpanGeneratorsAlt
import Definitions.hex_bc.hex_72.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_TaylorSpanLeBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module Formalism.MainNotions.Gaps.EtaleWeightGaps
open PoleLengthBounds

theorem PoleLengthBounds.taylorSpanLeBound : TaylorSpanLeBound := by sorry
