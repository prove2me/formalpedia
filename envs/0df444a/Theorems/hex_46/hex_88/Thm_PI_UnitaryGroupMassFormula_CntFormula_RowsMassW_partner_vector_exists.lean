-- Prove2me | Theorems.hex_46.hex_88.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_partner_vector_exists
-- name    : PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.partner_vector_exists
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:56:14.306784+00:00
-- url     : https://prove2.me/theorems/468816be-9656-5d87-998e-f0eb8fa8e791
-- title:
--   Rows Mass W: partner vector exists
-- statement:
--   The Rows Mass W construction uses the partner vector exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/PartnerVectorExists.lean#L129-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/PartnerVectorExists.lean#L129-L133

import Mathlib
import Definitions.hex_b5.hex_48.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_UnimodOneGenus
import Definitions.hex_eb.hex_6f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_PartnerVectorExists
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

theorem PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.partner_vector_exists : PartnerEx := by sorry
