-- Prove2me | Theorems.hex_07.hex_4f.Thm_PI_UnitaryGroupMassFormula_CntFormula_isIntegral_iff_mem_integer
-- name    : PI.UnitaryGroupMassFormula.CntFormula.isIntegral_iff_mem_integer
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:56:57.211174+00:00
-- url     : https://prove2.me/theorems/074f0017-f295-5ceb-bd60-8d992502e3bc
-- title:
--   Cnt Formula: is Integral iff mem integer
-- statement:
--   The Cnt Formula construction uses the is Integral iff mem integer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/DensGSO.lean#L11-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/DensGSO.lean#L11-L19

import Mathlib
import Definitions.hex_72.hex_95.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DensGS
import Definitions.hex_34.hex_88.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DensGSO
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
open NumberField Formalism.MainNotions.S
open Classical ValuativeRel

theorem PI.UnitaryGroupMassFormula.CntFormula.isIntegral_iff_mem_integer (F : Type) [Field F] [ValuativeRel F] (a : F) :
    IsIntegral 𝒪[F] a ↔ a ∈ 𝒪[F] := by sorry
