-- Prove2me | Theorems.hex_16.hex_dd.Thm_PI_UnitaryGroupMassFormula_CntFormula_flb_h_sum_right
-- name    : PI.UnitaryGroupMassFormula.CntFormula.flb_h_sum_right
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:56:54.770937+00:00
-- url     : https://prove2.me/theorems/16dd43da-6d4e-5d79-84ed-c499467eecb1
-- title:
--   Cnt Formula: flb h sum right
-- statement:
--   The Cnt Formula construction uses the flb h sum right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/FlbHZeroRight.lean#L71-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/FlbHZeroRight.lean#L71-L77

import Mathlib
import Definitions.hex_e6.hex_1b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DensGF
import Definitions.hex_2c.hex_cd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_FlbHZeroRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula
open Formalism.MainNotions.S Module
open ValuativeRel
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]

theorem PI.UnitaryGroupMassFormula.CntFormula.flb_h_sum_right {M : Loc.Model F E} {V : Type} [AddCommGroup V] [Module E V]
    (H : Loc.HermSp M V) {ι : Type} [Fintype ι] (x : V) (c : ι → E) (v : ι → V) :
    H.h x (∑ i, c i • v i) = ∑ i, M.L.cj (c i) * H.h x (v i) := by sorry
