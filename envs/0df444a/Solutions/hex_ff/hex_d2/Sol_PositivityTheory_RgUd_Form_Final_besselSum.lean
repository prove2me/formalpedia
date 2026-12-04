-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.Final.besselSum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T05:46:24.147041+00:00
-- url     : https://prove2.me/submissions/5130be8a-149e-4926-9be3-998ce8a3c367

import Definitions.hex_6e.hex_4c.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_SelfAdjointForms_StepForm
import Definitions.hex_6b.hex_2e.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_UnipotentBounds_UnipBLeDerUnipOne
import Definitions.hex_15.hex_3e.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_BesselSum
import Theorems.hex_69.hex_b6.Thm_PositivityTheory_RgUd_Form_Asm_asmForm
import Theorems.hex_d9.hex_10.Thm_PositivityTheory_RgUd_Form_LeviSmoothness_Final_stepForm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.Final
namespace PositivityTheory.RgUd.Form.Final
theorem _root_.solution (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] :
    PositivityTheory.RgUd.BesselSum k :=
  PositivityTheory.RgUd.Form.Asm.asmForm k (PositivityTheory.RgUd.Form.LeviSmoothness.Final.stepForm k)
end PositivityTheory.RgUd.Form.Final
