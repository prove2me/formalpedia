-- Prove2me | solution 1 for GlobalTheory.Cusp.Model.wittIndex_four
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:30:52.061137+00:00
-- url     : https://prove2.me/submissions/a14cfd06-ce49-4428-bf76-12cffb907939

import Mathlib
import Definitions.hex_32.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfBoundedContinuousInvariant
import Definitions.hex_aa.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstantOneNotCuspidalOfIsotropic
import Theorems.hex_4c.hex_61.Thm_GlobalTheory_Cusp_IsoFlag_k_le_wittIndex
import Theorems.hex_71.hex_e1.Thm_GlobalTheory_Cusp_two_mul_wittIndex_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set GlobalTheory.AutomorphicL2Unitary
open scoped ENNReal Pointwise
open GlobalTheory GlobalTheory.Cusp GlobalTheory.Cusp.Model
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Cusp.Model
theorem _root_.solution (D : D7) : wittIndex (four D) = 2 := by
  have h1 : 2 * wittIndex (four D) ≤ 4 := two_mul_wittIndex_le (four D)
  have h2 : 2 ≤ wittIndex (four D) := (columnFlag (isIsoSub_four D)).k_le_wittIndex
  omega
end GlobalTheory.Cusp.Model
