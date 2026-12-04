-- Prove2me | solution 1 for Formalism.L2.SG.NGPin.quot_St
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T20:29:39.33485+00:00
-- url     : https://prove2.me/submissions/817ae51f-1247-4cc8-82c4-f61062e042ca

import Mathlib
import Definitions.hex_b6.hex_ad.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGAnalytic
import Definitions.hex_e5.hex_16.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_FlagExtensionRegularity
import Definitions.hex_6d.hex_57.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NinfGClosed
import Definitions.hex_01.hex_eb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_WeilIndicatorMeasures_MeasurableUnitMulIndicator
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_2e.hex_ed.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RootMeasBig
import Definitions.hex_99.hex_87.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StepPinExistsOfPlace
import Theorems.hex_a3.hex_c5.Thm_Formalism_L2_SG_NGPin_quot_exists_gen
import Theorems.hex_47.hex_8e.Thm_Formalism_L2_SG_NGPin_isClosed_StG
import Theorems.hex_90.hex_34.Thm_Formalism_L2_SG_NGPin_muInf_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Topology NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped ENNReal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGPin
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (u u' : D.what₂.Word)
namespace Formalism.L2.SG.NGPin
theorem _root_.solution (γ : X.B.I.Ginf) (μR : Measure X.B.I.Ginf) (hR : IsHaarOnSet X.B.I (StInf X u u' γ) μR) :
    ∃ ν, IsQuotMeasS X.B.I μR ν := by
  obtain ⟨hsf, hne, hcon, hinv⟩ := hR
  haveI := hsf
  exact quot_exists_gen (StG X u u' γ) (isClosed_StG X u u' γ) (Formalism.L2.SG.ProjRows.muInf X.B.I) μR
    (fun h _ => muInf_map X h) hne hcon hinv
end Formalism.L2.SG.NGPin
