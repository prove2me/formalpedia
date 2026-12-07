-- Prove2me | solution 1 for GlobalTheory.CxForm.DensPow.row_mul_row
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T19:22:55.551551+00:00
-- url     : https://prove2.me/submissions/9652ee92-6014-4803-a7e3-6e231e040d3e

import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_c1.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopPowerHermitianFormDensity
import Theorems.hex_52.hex_71.Thm_P2M_GlobalTheory_CxForm_DensPow___mul___mul___mul___left_73322dce3d15

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CxForm
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CxForm GlobalTheory.CxForm.DensPow
variable {n : ℕ}
namespace GlobalTheory.CxForm.DensPow
theorem _root_.solution (a : Fin n) (w : Fin n → ℂ) : row a w * row a w = 0 := by
  apply Subtype.ext
  rw [Subalgebra.coe_mul, coe_row, dz]
  exact ι_mul_ι_mul_ι_mul_ι_left _ _ _
end GlobalTheory.CxForm.DensPow
