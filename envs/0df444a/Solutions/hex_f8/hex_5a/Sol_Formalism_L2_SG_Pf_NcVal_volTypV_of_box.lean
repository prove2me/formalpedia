-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcVal.volTypV_of_box
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T07:57:07.90264+00:00
-- url     : https://prove2.me/submissions/fb9d3762-5768-4fdb-a4fe-84301c8b1999

import Mathlib
import Definitions.hex_9d.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_CondAllPf
import Definitions.hex_89.hex_cf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_VolUTF
import Definitions.hex_05.hex_21.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_VolUHerm
import Definitions.hex_01.hex_87.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_VolUFinal
import Theorems.hex_e1.hex_8e.Thm_Formalism_L2_SG_Pf_NcVal_volTypV_of_herm
import Theorems.hex_13.hex_6a.Thm_Formalism_L2_SG_Pf_NcVal_volUHerm_of_box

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
variable {D : D7} (X : HidaSetting D) (u u' : D.what₂.Word) (ψ : AddChar (AF X.B.I.F) ℂ)
namespace Formalism.L2.SG.Pf.NcVal
theorem _root_.solution (hB : VolUHermBox X ψ) : VolTypV X u u' ψ :=
  volTypV_of_herm X u u' ψ (volUHerm_of_box X ψ hB)
end Formalism.L2.SG.Pf.NcVal
