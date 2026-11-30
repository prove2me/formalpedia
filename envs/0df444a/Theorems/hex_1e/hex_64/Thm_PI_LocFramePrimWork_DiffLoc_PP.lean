-- Prove2me | Theorems.hex_1e.hex_64.Thm_PI_LocFramePrimWork_DiffLoc_PP
-- name    : PI.LocFramePrimWork.DiffLoc_PP
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T08:11:46.250927+00:00
-- url     : https://prove2.me/theorems/1e644e1f-f770-41a3-9970-c5b1925fc104
-- title:
--   Loc Frame Prim Work: Diff Loc PP
-- statement:
--   The Loc Frame Prim Work construction uses the Diff Loc PP property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalPrimitiveFrame/DiffLoc.lean#L98-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalPrimitiveFrame/DiffLoc.lean#L98-L99

import Definitions.hex_d8.hex_2d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalPrimitiveFrame_StepsTop
import Definitions.hex_a5.hex_f6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalPrimitiveFrame_DiffLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.LocFramePrimWork
open NumberField IsDedekindDomain PI.LocFramePrim
open scoped TensorProduct Pointwise
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (v : HeightOneSpectrum (𝓞 F))

theorem PI.LocFramePrimWork.DiffLoc_PP : DiffLoc_P (E := E) v * DiffLoc_P (E := E) v = DiffLoc_P (E := E) v := by sorry
