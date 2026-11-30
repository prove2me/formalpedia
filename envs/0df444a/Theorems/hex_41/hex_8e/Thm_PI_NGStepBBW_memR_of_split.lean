-- Prove2me | Theorems.hex_41.hex_8e.Thm_PI_NGStepBBW_memR_of_split
-- name    : PI.NGStepBBW.memR_of_split
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T23:26:41.155398+00:00
-- url     : https://prove2.me/theorems/418e4c25-4953-5a27-a146-e3f39986691d
-- title:
--   NGStep BBW: mem R of split
-- statement:
--   The NGStep BBW construction uses the mem R of split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DualCountBound/HaarIdx.lean#L59-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DualCountBound/HaarIdx.lean#L59-L70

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

theorem PI.NGStepBBW.memR_of_split {M : Model F E} {g : SplitG M.L} (h : M.split = some g) (y : E) (a b : 𝒪[F])
    (hy : g.e y = ((g.q : F) * a, (g.q : F) * b)) : y ∈ M.R := by sorry
