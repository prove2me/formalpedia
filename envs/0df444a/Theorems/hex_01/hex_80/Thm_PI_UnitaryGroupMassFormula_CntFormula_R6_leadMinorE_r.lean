-- Prove2me | Theorems.hex_01.hex_80.Thm_PI_UnitaryGroupMassFormula_CntFormula_R6_leadMinorE_r
-- name    : PI.UnitaryGroupMassFormula.CntFormula.R6.leadMinorE_r
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:53:55.736387+00:00
-- url     : https://prove2.me/theorems/01803bb4-8c4f-59b2-b532-9f09f6a9ef0c
-- title:
--   R6: lead Minor E r
-- statement:
--   The R6 construction uses the lead Minor E r property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/GramDeterminantFormula.lean#L119-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/GramDeterminantFormula.lean#L119-L124

import Mathlib
import Definitions.hex_7b.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DifferentIdealPowers
import Definitions.hex_ad.hex_c0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_GramDeterminantFormula
import Theorems.hex_5c.hex_51.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_adjugate

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Polynomial
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.R6
open Formalism.L2.SG.CntLocal Formalism.MainNotions.S
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem PI.UnitaryGroupMassFormula.CntFormula.R6.leadMinorE_r (D : Formalism.BasicNotions.D7) (Z : MatZ D) :
    leadMinorE Z D.R.rS = Z.adjugate (Fin.last D.R.rS) (Fin.last D.R.rS) := by sorry
