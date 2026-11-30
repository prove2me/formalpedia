-- Prove2me | Theorems.hex_40.hex_72.Thm_PI_UnitaryGroupMassFormula_CntFormula_R6_norm_mass_assembly
-- name    : PI.UnitaryGroupMassFormula.CntFormula.R6.norm_mass_assembly
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:02:06.199209+00:00
-- url     : https://prove2.me/theorems/4072de89-916f-4279-be34-7d4883eff40f
-- title:
--   R6: norm mass assembly
-- statement:
--   The R6 construction uses the norm mass assembly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/CountCoeEqMultiplicity.lean#L49-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/CountCoeEqMultiplicity.lean#L49-L141

import Mathlib
import Definitions.hex_77.hex_3b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_VFEqEmultiplicity
import Definitions.hex_92.hex_3c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_CountCoeEqMultiplicity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module IsDedekindDomain Formalism.HermitianLattices.Ext.L3
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.R6

theorem PI.UnitaryGroupMassFormula.CntFormula.R6.norm_mass_assembly : NormAssembly := by sorry
