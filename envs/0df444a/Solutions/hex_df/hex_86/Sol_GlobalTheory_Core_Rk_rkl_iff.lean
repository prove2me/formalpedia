-- Prove2me | solution 1 for GlobalTheory.Core.Rk.rkl_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T17:17:09.824392+00:00
-- url     : https://prove2.me/submissions/c19fb9cc-4594-4ab9-8ab9-9b1ee5836a57

import Mathlib
import Definitions.hex_d3.hex_68.Def_Formalism_LocalRingCardinality_DataAmbForm
import Definitions.hex_57.hex_d5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FiniteDimensionalMram
import Theorems.hex_b0.hex_fe.Thm_GlobalTheory_Core_Rk_finrank_Nu
import Theorems.hex_72.hex_7a.Thm_GlobalTheory_Core_Rk_rkL_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk
open NumberField Formalism.BasicNotions Module
variable (D : D7) (Am : AmbForm D (RowSide.sharp D)) (u : D.what₂.Word)
namespace GlobalTheory.Core.Rk
theorem _root_.solution : RKL D Am u ↔ PhiRat D Am u ∧ RK D u := by
  refine and_congr_right fun h => ?_
  unfold RK RKC
  rw [rkL_eq D Am u h, finrank_Nu]
  rfl
end GlobalTheory.Core.Rk
