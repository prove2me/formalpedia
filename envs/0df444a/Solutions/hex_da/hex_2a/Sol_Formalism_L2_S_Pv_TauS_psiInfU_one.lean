-- Prove2me | solution 1 for Formalism.L2.S.Pv.TauS.psiInfU_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:59:35.873637+00:00
-- url     : https://prove2.me/submissions/088a613c-44b5-49f2-bf56-eaf3446ae7e0

import Mathlib
import Definitions.hex_75.hex_4e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_EnergyInst
import Definitions.hex_e3.hex_2f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ProductExactness
import Definitions.hex_e9.hex_88.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_HJSpanLtZero
import Theorems.hex_e1.hex_74.Thm_Formalism_L2_S_Pv_TauS_psiR_one
import Theorems.hex_92.hex_ae.Thm_Formalism_L2_S_Pv_TauS_hfe_X
import Theorems.hex_de.hex_78.Thm_Formalism_L2_S_Pv_TauS_hfz_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped InnerProductSpace ComplexConjugate ENNReal
open Matrix
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.Pv Formalism.L2.S.Pv.TauS
open Formalism.L2.SG.HidaSetting
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
namespace Formalism.L2.S.Pv.TauS
theorem _root_.solution (u : D.what₂.Word) : X.psiInfU u 1 = 1 := by
  unfold HidaSetting.psiInfU psiInf
  refine Finset.prod_eq_one (fun v _ => ?_)
  have h1 : uMat ((1 : X.B.I.Ginf) v) = 1 := rfl
  rw [h1]
  exact psiR_one (X.B.I.ε v) X.B.g (hfe_X X v) (hfz_X X u v)
end Formalism.L2.S.Pv.TauS
