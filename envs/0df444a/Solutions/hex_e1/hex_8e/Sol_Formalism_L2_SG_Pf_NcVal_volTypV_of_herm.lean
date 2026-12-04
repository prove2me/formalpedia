-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcVal.volTypV_of_herm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T07:51:33.504565+00:00
-- url     : https://prove2.me/submissions/9fc0832f-749a-427d-9353-149295ee785f

import Mathlib
import Definitions.hex_9d.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_CondAllPf
import Definitions.hex_89.hex_cf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_VolUTF
import Definitions.hex_05.hex_21.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_VolUHerm
import Definitions.hex_01.hex_87.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_VolUFinal
import Theorems.hex_ef.hex_b6.Thm_Formalism_L2_SG_Pf_NcVal_volTTFCong_of
import Theorems.hex_60.hex_cd.Thm_Formalism_L2_SG_Pf_NcVal_volTypV_of_cnt
import Theorems.hex_bb.hex_90.Thm_Formalism_L2_SG_Pf_conductor_inverse_different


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
theorem _root_.solution (hH : VolUHerm X ψ) : VolTypV X u u' ψ :=
  volTypV_of_cnt X u u' ψ Formalism.L2.SG.Pf.conductor_inverse_different (fun hh => hH hh.1 hh.2.1)
    (fun _ v hv => volTTFCong_of X u u' v hv)
end Formalism.L2.SG.Pf.NcVal
