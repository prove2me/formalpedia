-- Prove2me | solution 1 for GlobalTheory.HoweTranspose.rpow_inv_half
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:09:31.428111+00:00
-- url     : https://prove2.me/submissions/6903136d-b1ba-4bbb-862a-c253e1260e25

import Mathlib
import Definitions.hex_be.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweDualityGL_c4f3064dc8a43034
import Definitions.hex_23.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OmQuotientTransposeInverse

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
open GlobalTheory GlobalTheory.HoweTranspose
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.HoweTranspose
theorem _root_.solution {a : ℝ} (ha : 0 < a) (c : ℝ) : (a⁻¹) ^ (c / 2) = a ^ (-c / 2) := by
  rw [Real.inv_rpow ha.le, ← Real.rpow_neg ha.le, neg_div]
end GlobalTheory.HoweTranspose
