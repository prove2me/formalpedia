-- Prove2me | Theorems.hex_17.hex_e1.Thm_PI_UnitaryGroupMassFormula_CntFormula_eichE_symm_apply
-- name    : PI.UnitaryGroupMassFormula.CntFormula.eichE_symm_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:49:57.610796+00:00
-- url     : https://prove2.me/theorems/17e13bfd-bd36-4165-a458-e2f88f3f381a
-- title:
--   Cnt Formula: eich E symm apply
-- statement:
--   The Cnt Formula construction uses the eich E symm apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/EichESymmApply.lean#L78-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/EichESymmApply.lean#L78-L79

import Mathlib
import Definitions.hex_35.hex_f6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_EichLApply
import Definitions.hex_00.hex_df.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_EichESymmApply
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
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem PI.UnitaryGroupMassFormula.CntFormula.eichE_symm_apply (D : Formalism.BasicNotions.D7) (a : Fin D.R.rS) (y0 : (VS D).V) (hy : InW D y0) (v : (VS D).V) :
    (eichE D a y0 hy).symm v = eichL D (D.sp.hypE a) (-((2 : D.host.E) • y0)) (-2 * (VS D).hT y0 y0) v := by sorry
