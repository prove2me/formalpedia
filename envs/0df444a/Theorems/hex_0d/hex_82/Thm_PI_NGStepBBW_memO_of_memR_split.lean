-- Prove2me | Theorems.hex_0d.hex_82.Thm_PI_NGStepBBW_memO_of_memR_split
-- name    : PI.NGStepBBW.memO_of_memR_split
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:02:19.24512+00:00
-- url     : https://prove2.me/theorems/0d82f06c-7cf7-45ff-a2e7-213c5c001ca3
-- title:
--   NGStep BBW: mem O of mem R split
-- statement:
--   The NGStep BBW construction uses the mem O of mem R split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DualCountBound/HaarIdx.lean#L72-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DualCountBound/HaarIdx.lean#L72-L92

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

theorem PI.NGStepBBW.memO_of_memR_split {M : Model F E} {g : SplitG M.L} (h : M.split = some g) {x : E}
    (hx : x ∈ M.R) : x ∈ M.L.O := by sorry
