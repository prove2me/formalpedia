-- Prove2me | Theorems.hex_08.hex_62.Thm_PI_UnitaryGroupMassFormula_CntFormula_densMult_of
-- name    : PI.UnitaryGroupMassFormula.CntFormula.densMult_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:30:23.654672+00:00
-- url     : https://prove2.me/theorems/0862b531-09bb-5f19-99c0-75e3aaa7bd55
-- title:
--   Cnt Formula: dens Mult of
-- statement:
--   The Cnt Formula construction uses the dens Mult of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/DensMultOf.lean#L28-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/DensMultOf.lean#L28-L37

import Mathlib
import Definitions.hex_36.hex_bb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_Development
import Definitions.hex_3f.hex_f6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DensMultOf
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
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal IsDedekindDomain
open Classical ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem PI.UnitaryGroupMassFormula.CntFormula.densMult_of (hG : DensGood) (hZ : PrimeZeta2) : DensMult := by sorry
