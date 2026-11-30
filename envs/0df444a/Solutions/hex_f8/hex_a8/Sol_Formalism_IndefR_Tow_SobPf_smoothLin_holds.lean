-- Prove2me | solution 1 for Formalism.IndefR.Tow.SobPf.smoothLin_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:25:47.153607+00:00
-- url     : https://prove2.me/submissions/6c958e35-78c7-48a2-91ad-9432216e6791

import Definitions.hex_d1.hex_38.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfSt
import Definitions.hex_44.hex_79.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_OrbStPf
import Definitions.hex_96.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ChainRuleSmooth_ExpIntertwine
import Definitions.hex_88.hex_8d.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfA
import Theorems.hex_da.hex_1e.Thm_Formalism_IndefR_Tow_OrbStPf_smoothVec_add
import Theorems.hex_5c.hex_1f.Thm_Formalism_IndefR_Tow_OrbStPf_smoothVec_smul
import Theorems.hex_b6.hex_e1.Thm_Formalism_IndefR_Tow_OrbStPf_smoothVec_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Mult
  MeasureTheory Matrix Filter Topology
open scoped ContDiff
open Formalism Formalism.IndefR Formalism.IndefR.Tow Formalism.IndefR.Tow.SobPf
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
namespace Formalism.IndefR.Tow.SobPf
theorem _root_.solution : SmoothLin := by
  intro n H _ _ G π hπ
  exact ⟨OrbStPf.smoothVec_zero, fun c u v hu hv =>
    OrbStPf.smoothVec_add (OrbStPf.smoothVec_smul c hu) hv⟩
end Formalism.IndefR.Tow.SobPf
