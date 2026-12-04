-- Prove2me | Theorems.hex_38.hex_9d.Thm_Formalism_L2_SG_Pf_NcVal_OmVSt_OmW_isCMExt_sig
-- name    : Formalism.L2.SG.Pf.NcVal.OmVSt.OmW.isCMExt_sig
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:50:58.951916+00:00
-- url     : https://prove2.me/theorems/389de459-5da0-5f90-b8ec-4dd6ac801e41
-- title:
--   Om W: is CMExt sig
-- statement:
--   The Om W construction uses the is CMExt sig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ValuationLocalVolumes/OmVLatHolds.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ValuationLocalVolumes/OmVLatHolds.lean#L13-L14

import Mathlib
import Definitions.hex_82.hex_f6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_LocalGramMatrixFrame
import Definitions.hex_3f.hex_64.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_OmVLatHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcVal Formalism.L2.SG.Pf.NcVal.OmVSt Formalism.L2.SG.Pf.NcVal.OmVSt.OmW
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocVol Formalism.L2.SG.TypedSets Formalism.L2.SG.Sub Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
  MeasureTheory NumberField IsDedekindDomain
variable {D : D7} (X : HidaSetting D) (u' : D.what₂.Word) (ψ : AddChar (AF X.B.I.F) ℂ)

theorem Formalism.L2.SG.Pf.NcVal.OmVSt.OmW.isCMExt_sig : IsCMExt X.B.I.F X.B.I.E X.B.I.cm.sig := by sorry
