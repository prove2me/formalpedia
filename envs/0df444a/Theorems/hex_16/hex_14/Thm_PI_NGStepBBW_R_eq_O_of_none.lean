-- Prove2me | Theorems.hex_16.hex_14.Thm_PI_NGStepBBW_R_eq_O_of_none
-- name    : PI.NGStepBBW.R_eq_O_of_none
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:26:40.921846+00:00
-- url     : https://prove2.me/theorems/1614a56a-4147-5ef5-8774-aa050fbde523
-- title:
--   NGStep BBW: R eq O of none
-- statement:
--   The NGStep BBW construction uses the R eq O of none property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DualCountBound/HaarIdx.lean#L55-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DualCountBound/HaarIdx.lean#L55-L57

import Definitions.hex_d5.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DualCountBound_IsOpenLocO
import Definitions.hex_72.hex_5b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DualCountBound_HaarIdx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open ValuativeRel MeasureTheory
open PI PI.NGStepBBW
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG Formalism.L2.SG.NGDict
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]

theorem PI.NGStepBBW.R_eq_O_of_none {M : Model F E} (h : M.split = none) : M.R = M.L.O := by sorry
