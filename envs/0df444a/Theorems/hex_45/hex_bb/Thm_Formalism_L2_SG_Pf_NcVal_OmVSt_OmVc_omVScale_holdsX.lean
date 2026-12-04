-- Prove2me | Theorems.hex_45.hex_bb.Thm_Formalism_L2_SG_Pf_NcVal_OmVSt_OmVc_omVScale_holdsX
-- name    : Formalism.L2.SG.Pf.NcVal.OmVSt.OmVc.omVScale_holdsX
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:38:09.474482+00:00
-- url     : https://prove2.me/theorems/45bb5f5f-cc9d-5b0a-9f07-f13d50019224
-- title:
--   Om Vc: om VScale holds X
-- statement:
--   The Om Vc construction uses the om VScale holds X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ValuationLocalVolumes/OmVScaleHoldsX.lean#L9-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ValuationLocalVolumes/OmVScaleHoldsX.lean#L9-L11

import Mathlib
import Definitions.hex_3e.hex_cb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_OmVScaleHolds
import Definitions.hex_21.hex_10.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcXOmVSt
import Definitions.hex_8a.hex_6c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_OmVScaleHoldsX
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcVal Formalism.L2.SG.Pf.NcVal.OmVSt Formalism.L2.SG.Pf.NcVal.OmVSt.OmVc
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes

theorem Formalism.L2.SG.Pf.NcVal.OmVSt.OmVc.omVScale_holdsX {D : D7} (X : HidaSetting D) (u' : D.what₂.Word) (ψ : AddChar (AF X.B.I.F) ℂ) :
    Formalism.L2.SG.Pf.NcX.OmVSt.OmVScale X u' ψ := by sorry
