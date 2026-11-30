-- Prove2me | solution 1 for GlobalTheory.UPel.HT.Datum.adjE_adjE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T22:42:57.101459+00:00
-- url     : https://prove2.me/submissions/708f8507-88e9-4a65-92b2-2004f025494d

import Mathlib
import Definitions.hex_84.hex_2f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIntMulIntegral
import Definitions.hex_31.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemUQptsStarCIff
import Theorems.hex_46.hex_67.Thm_GlobalTheory_UPel_HT_Datum_EFQ_adjE_right

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open scoped TensorProduct
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT
variable {p : ℕ} [Fact p.Prime] (D : Datum p)
namespace GlobalTheory.UPel.HT
namespace Datum
theorem _root_.solution (g : Module.End ℚ D.VQ) : D.adjE (D.adjE g) = g :=
  D.end_ext fun x y => by rw [D.EFQ_adjE_left, D.EFQ_adjE_right]
end Datum
end GlobalTheory.UPel.HT
