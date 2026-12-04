-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcVal.volTypV_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T08:00:56.803248+00:00
-- url     : https://prove2.me/submissions/2fef9fa3-e12e-4ef7-ac73-de58489ff640

import Mathlib
import Definitions.hex_b2.hex_ea.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_VolUHermBoxHolds
import Definitions.hex_83.hex_a2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_VolVFinal
import Theorems.hex_f8.hex_5a.Thm_Formalism_L2_SG_Pf_NcVal_volTypV_of_box
import Theorems.hex_84.hex_b9.Thm_Formalism_L2_SG_Pf_NcVal_volUHermBox_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcVal
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.LocVol Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.Pf.NcVal
theorem _root_.solution {D : D7} (X : HidaSetting D) (u u' : D.what₂.Word) (ψ : AddChar (AF X.B.I.F) ℂ) :
    VolTypV X u u' ψ :=
  volTypV_of_box X u u' ψ (volUHermBox_holds X ψ)
end Formalism.L2.SG.Pf.NcVal
