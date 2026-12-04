-- Prove2me | solution 1 for GlobalTheory.Core.Rk.Top.Model.not_isJ_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T03:09:16.501973+00:00
-- url     : https://prove2.me/submissions/5eb79a30-2b44-4669-8641-e5c829a98b94

import Mathlib
import Definitions.hex_cb.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TopFormula
import Definitions.hex_02.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryEqRealMulFiniteSplit
import Definitions.hex_ed.hex_27.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TopLevExists
import Theorems.hex_1c.hex_d3.Thm_GlobalTheory_Core_Rk_Top_Model_valC_ne_bot
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.Forms
open scoped TensorProduct
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk GlobalTheory.Core.Rk.Top GlobalTheory.Core.Rk.Top.Model
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {u : D.what₂.Word}
namespace GlobalTheory.Core.Rk.Top.Model
theorem _root_.solution {S : D.what₂.Tau → SPar} (M : DSModel D.sp.X' S) : ¬ IsJ u M 0 := fun h =>
  valC_ne_bot _ _ (h.range.symm.trans LinearMap.range_zero)
end GlobalTheory.Core.Rk.Top.Model
