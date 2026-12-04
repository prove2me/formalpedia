-- Prove2me | solution 1 for Formalism.L2.SG.Pf.NcVal.OmVSt.OmW.omV_of_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:41:57.334707+00:00
-- url     : https://prove2.me/submissions/6c2e8d98-1763-464d-ad80-93a81252bc98

import Mathlib
import Definitions.hex_d6.hex_c5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_ValNonneg
import Definitions.hex_3f.hex_64.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_OmVLatHolds
import Definitions.hex_c9.hex_45.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_OmVUnramHolds
import Definitions.hex_e4.hex_6e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_NegNatUnit
import Definitions.hex_8b.hex_72.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_FrameVectorMemBaseLattice
import Definitions.hex_07.hex_45.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ValuationLocalVolumes_OmVOfOpen
import Theorems.hex_63.hex_69.Thm_Formalism_L2_SG_Pf_NcVal_OmVSt_OmW_omVDet_holds
import Theorems.hex_f0.hex_48.Thm_Formalism_L2_SG_Pf_NcVal_OmVSt_OmW_omVGram_holds
import Theorems.hex_46.hex_d7.Thm_Formalism_L2_SG_Pf_NcVal_OmVSt_OmW_omVLat_holds
import Theorems.hex_6d.hex_bc.Thm_Formalism_L2_SG_Pf_NcVal_OmVSt_OmW_omVMem_of
import Theorems.hex_de.hex_d9.Thm_Formalism_L2_SG_Pf_NcVal_OmVSt_OmW_omVPrim_of
import Theorems.hex_81.hex_49.Thm_Formalism_L2_SG_Pf_NcVal_OmVSt_OmW_omVSD_of
import Theorems.hex_f2.hex_08.Thm_Formalism_L2_SG_Pf_NcVal_OmVSt_OmW_omVStd_holds
import Theorems.hex_5a.hex_e0.Thm_Formalism_L2_SG_Pf_NcVal_OmVSt_OmW_omVUnram_holds
import Theorems.hex_50.hex_d3.Thm_P2M_Formalism_L2_SG_Pf_NcVal_OmVSt_OmW_omV_of__86f4bc934086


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
variable {D : D7} (X : HidaSetting D) (u' : D.what₂.Word) (ψ : AddChar (AF X.B.I.F) ℂ)
namespace Formalism.L2.SG.Pf.NcVal.OmVSt.OmW
theorem _root_.solution (hSDB : OmVSDBwd X) (hMem : OmVMemEF X u') (hZ : OmVZPrim X u')
    (hScale : OmVScale X u' ψ) (hBad : OmVBadT X u' ψ) (hLocU : OmVLocU X ψ) :
    Formalism.L2.SG.Pf.NcVal.OmV X u' ψ :=
  omV_of' X u' ψ (omVStd_holds X ψ) (omVLat_holds X) (omVSD_of X hSDB) (omVUnram_holds X)
    (omVPrim_of X u' (omVMem_of X u' hMem) hZ) (omVGram_holds X u') (omVDet_holds X u') hScale hBad hLocU
end Formalism.L2.SG.Pf.NcVal.OmVSt.OmW
