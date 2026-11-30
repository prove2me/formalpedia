-- Prove2me | Theorems.hex_2b.hex_f1.Thm_PI_UnitaryGroupMassFormula_CntFormula_cntFormula_of
-- name    : PI.UnitaryGroupMassFormula.CntFormula.cntFormula_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:30:18.446512+00:00
-- url     : https://prove2.me/theorems/2bf18087-9369-5e51-b7db-a10077255c50
-- title:
--   Cnt Formula: cnt Formula of
-- statement:
--   The Cnt Formula construction uses the cnt Formula of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/Development.lean#L48-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/Development.lean#L48-L63

import Mathlib
import Definitions.hex_72.hex_ff.Def_Formalism_PeriodIntegrals_CntLocalParts
import Definitions.hex_36.hex_bb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_Development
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
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal
open Classical ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem PI.UnitaryGroupMassFormula.CntFormula.cntFormula_of (h1 : OrbitFinite) (h2 : DensIndep) (h3 : DensMult) (h4 : MassAtUnif) :
    PI.CntLocalParts.FormulaAll := by sorry
