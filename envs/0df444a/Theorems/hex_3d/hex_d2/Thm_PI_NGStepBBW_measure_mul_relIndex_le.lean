-- Prove2me | Theorems.hex_3d.hex_d2.Thm_PI_NGStepBBW_measure_mul_relIndex_le
-- name    : PI.NGStepBBW.measure_mul_relIndex_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:44:36.611261+00:00
-- url     : https://prove2.me/theorems/3dd2a019-d40e-59ad-81bb-cd3ddd64dea4
-- title:
--   NGStep BBW: measure mul rel Index le
-- statement:
--   The NGStep BBW construction uses the measure mul rel Index le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DualCountBound/HaarIdx.lean#L12-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DualCountBound/HaarIdx.lean#L12-L48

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

theorem PI.NGStepBBW.measure_mul_relIndex_le {G : Type} [AddGroup G] [MeasurableSpace G] [MeasurableAdd G]
    (μ : Measure G) [μ.IsAddLeftInvariant] {H K : AddSubgroup G} (hHK : H ≤ K)
    (hH : MeasurableSet (H : Set G)) :
    μ (H : Set G) * (H.relIndex K : ENNReal) ≤ μ (K : Set G) := by sorry
