-- Prove2me | Theorems.hex_28.hex_d9.Thm_PI_UnitaryGroupMassFormula_CntFormula_resChar_mem
-- name    : PI.UnitaryGroupMassFormula.CntFormula.resChar_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:55:27.427743+00:00
-- url     : https://prove2.me/theorems/28d9c787-f8af-5f2d-9a7f-42bd882cc625
-- title:
--   Cnt Formula: res Char mem
-- statement:
--   The Cnt Formula construction uses the res Char mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/ResCharLeAbsNorm.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/ResCharLeAbsNorm.lean#L25-L27

import Mathlib
import Definitions.hex_3f.hex_f6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DensMultOf
import Definitions.hex_b9.hex_a9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_ResCharLeAbsNorm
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
open NumberField IsDedekindDomain
set_option linter.style.haveILetI false
variable {K : Type} [Field K] [NumberField K]

theorem PI.UnitaryGroupMassFormula.CntFormula.resChar_mem (p : HeightOneSpectrum (𝓞 K)) : ((resChar p : ℕ) : 𝓞 K) ∈ p.asIdeal := by sorry
