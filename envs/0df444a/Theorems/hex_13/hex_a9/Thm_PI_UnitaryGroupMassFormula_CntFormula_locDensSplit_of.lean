-- Prove2me | Theorems.hex_13.hex_a9.Thm_PI_UnitaryGroupMassFormula_CntFormula_locDensSplit_of
-- name    : PI.UnitaryGroupMassFormula.CntFormula.locDensSplit_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:56:55.845133+00:00
-- url     : https://prove2.me/theorems/13a9f9f9-a9c4-5515-9e7b-a9bec9b06ecd
-- title:
--   Cnt Formula: loc Dens Split of
-- statement:
--   The Cnt Formula construction uses the loc Dens Split of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/DensGS.lean#L29-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/DensGS.lean#L29-L43

import Mathlib
import Definitions.hex_fd.hex_e3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DensAtGoodOf
import Definitions.hex_86.hex_38.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_DensSplit
import Definitions.hex_72.hex_95.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DensGS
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

theorem PI.UnitaryGroupMassFormula.CntFormula.locDensSplit_of (h : SplitCount) : LocDensSplit := by sorry
