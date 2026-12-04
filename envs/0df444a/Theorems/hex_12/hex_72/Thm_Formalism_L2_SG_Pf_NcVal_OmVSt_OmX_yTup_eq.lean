-- Prove2me | Theorems.hex_12.hex_72.Thm_Formalism_L2_SG_Pf_NcVal_OmVSt_OmX_yTup_eq
-- name    : Formalism.L2.SG.Pf.NcVal.OmVSt.OmX.yTup_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:45:06.832504+00:00
-- url     : https://prove2.me/theorems/1272e811-93ba-52b1-9de3-7f1f8c082ddc
-- title:
--   Om X: y Tup eq
-- statement:
--   The Om X construction uses the y Tup eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ValuationLocalVolumes/BaseLatticeLeSecondIsotropic.lean#L124-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ValuationLocalVolumes/BaseLatticeLeSecondIsotropic.lean#L124-L127

import Mathlib
import Definitions.hex_08.hex_47.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_OmVZPrimHolds
import Definitions.hex_a0.hex_f4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_BaseLatticeLeSecondIsotropic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcVal Formalism.L2.SG.Pf.NcVal.OmVSt Formalism.L2.SG.Pf.NcVal.OmVSt.OmX
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocVol Formalism.L2.SG.TypedSets Formalism.L2.SG.Sub Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
  NumberField IsDedekindDomain Formalism.L2.SG.Pf.NcVal.OmVSt.OmW
open scoped TensorProduct
variable {D : D7} (X : HidaSetting D) (u' : D.what₂.Word)

theorem Formalism.L2.SG.Pf.NcVal.OmVSt.OmX.yTup_eq (v : PlX X) (i : Fin (D.R.rS + 1 + D.R.rS)) :
    yTup X u' v i = sc (E := X.B.I.E) v (scl X v i) •
      ratV (F := X.B.I.F) (Fv X.B.I.F v) (crdOf X.B.I X.ιE X.bas (hv X u' i)) := by sorry
