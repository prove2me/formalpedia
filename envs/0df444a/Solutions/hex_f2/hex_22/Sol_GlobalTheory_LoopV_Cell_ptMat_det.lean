-- Prove2me | solution 1 for GlobalTheory.LoopV.Cell.ptMat_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:56:36.637622+00:00
-- url     : https://prove2.me/submissions/3fbd94d8-d0e8-4d5f-98fd-774eef9a5187

import Mathlib
import Definitions.hex_cb.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OfRoots
import Definitions.hex_a2.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramUnipotentStabilizerBruhatCellConjRoot
import Theorems.hex_7f.hex_8f.Thm_GlobalTheory_LoopV_Cell_ptMat_monomial
import Theorems.hex_1a.hex_e8.Thm_GlobalTheory_LoopV_Cell_mono_mul_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.MainNotions.S GlobalTheory.LoopV
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.LoopV GlobalTheory.LoopV.Cell
variable {K : Type} [Field K] {N : ℕ}
namespace GlobalTheory.LoopV.Cell
theorem _root_.solution (p : Point K N) : IsUnit (ptMat p).det := by
  obtain ⟨σ, d, hd, hw⟩ := ptMat_monomial p
  exact Matrix.isUnit_det_of_right_inverse (mono_mul_inv hd hw)
end GlobalTheory.LoopV.Cell
