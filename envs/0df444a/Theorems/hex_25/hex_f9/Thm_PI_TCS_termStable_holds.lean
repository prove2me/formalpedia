-- Prove2me | Theorems.hex_25.hex_f9.Thm_PI_TCS_termStable_holds
-- name    : PI.TCS.termStable_holds
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:21:59.917962+00:00
-- url     : https://prove2.me/theorems/25f9f847-afae-5de1-b062-d813cc3bec6c
-- title:
--   TCS: term Stable holds
-- statement:
--   The TCS construction uses the term Stable holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermCarrierStability/TermStableHolds.lean#L43-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermCarrierStability/TermStableHolds.lean#L43-L67

import Mathlib
import Definitions.hex_be.hex_b0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermCarrierStability_AdmissibleStableUnderFrameChange
import Definitions.hex_83.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermCarrierStability_MemSpanImageEquiv
import Definitions.hex_e1.hex_e9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermCarrierStability_TermStableHolds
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
open PI PI.TCS
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem PI.TCS.termStable_holds (D : D7) (u u' : D.what₂.Word) : TermStable D u u' := by sorry
