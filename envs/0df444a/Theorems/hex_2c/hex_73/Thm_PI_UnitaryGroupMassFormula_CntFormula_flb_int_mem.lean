-- Prove2me | Theorems.hex_2c.hex_73.Thm_PI_UnitaryGroupMassFormula_CntFormula_flb_int_mem
-- name    : PI.UnitaryGroupMassFormula.CntFormula.flb_int_mem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:56:55.612986+00:00
-- url     : https://prove2.me/theorems/2c7341b1-b37e-56ee-acdf-070fbcb7f183
-- title:
--   Cnt Formula: flb int mem
-- statement:
--   The Cnt Formula construction uses the flb int mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/FlbHZeroRight.lean#L11-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/FlbHZeroRight.lean#L11-L13

import Mathlib
import Definitions.hex_e6.hex_1b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DensGF
import Definitions.hex_2c.hex_cd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_FlbHZeroRight
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem PI.UnitaryGroupMassFormula.CntFormula.flb_int_mem {F E : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [CommRing E]
    [Algebra F E] [TopologicalSpace E] (L : Loc.LocE F E) (a : 𝒪[F]) : algebraMap F E a ∈ L.O := by sorry
