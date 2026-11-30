-- Prove2me | solution 1 for P2M_GlobalTheory_HoweZero_nabs_one__07de4fb360f3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:26:28.087464+00:00
-- url     : https://prove2.me/submissions/aa79c397-843d-4ef7-a411-134542b33007

import Mathlib
import Definitions.hex_be.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweDualityGL_c4f3064dc8a43034
import Definitions.hex_3e.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OmQuotientTrivialRankZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.HoweZero
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.HoweZero
theorem _root_.solution : nabs k 1 = 1 := by simp [nabs]
end GlobalTheory.HoweZero
