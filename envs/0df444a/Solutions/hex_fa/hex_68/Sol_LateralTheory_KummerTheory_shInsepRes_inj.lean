-- Prove2me | solution 1 for LateralTheory.KummerTheory.shInsepRes_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:27:54.944175+00:00
-- url     : https://prove2.me/submissions/dc900492-b1db-4f40-949f-f44ed669c20a

import Definitions.hex_3c.hex_88.Def_Development_EtaleCohomology_KummerTheory_SHInsepPf
import Definitions.hex_b9.hex_7e.Def_Development_EtaleCohomology_KummerTheory_SHInsepResPf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open Polynomial
open LateralTheory LateralTheory.KummerTheory
variable (κ K A : Type) [Field κ] [Field K] [Algebra κ K] [IsPurelyInseparable κ K] [CommRing A]
  [Algebra κ A]
omit [IsPurelyInseparable κ K]
namespace LateralTheory.KummerTheory
theorem _root_.solution : Function.Injective (algebraMap A (A ⊗[κ] K)) :=
  Algebra.TensorProduct.includeLeft_injective (S := A) (algebraMap κ K).injective
end LateralTheory.KummerTheory
