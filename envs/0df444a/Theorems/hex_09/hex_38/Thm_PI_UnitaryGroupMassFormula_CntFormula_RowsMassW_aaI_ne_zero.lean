-- Prove2me | Theorems.hex_09.hex_38.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_aaI_ne_zero
-- name    : PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.aaI_ne_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:54:22.412134+00:00
-- url     : https://prove2.me/theorems/0938c18e-9acc-5187-b869-23ed92c4e2dc
-- title:
--   Rows Mass W: aa I ne zero
-- statement:
--   The Rows Mass W construction uses the aa I ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/CoordLInjective.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/CoordLInjective.lean#L23-L25

import Mathlib
import Definitions.hex_b5.hex_48.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_UnimodOneGenus
import Definitions.hex_94.hex_b0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IntegralHeckeForms
import Definitions.hex_87.hex_98.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_CoordLInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.BasicNotions Formalism.L2.SG.CntLocal
open Classical
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)

theorem PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.aaI_ne_zero (a : Fin D.R.rS) : aaI D a ≠ 0 := by sorry
