-- Prove2me | solution 1 for GlobalTheory.T.hermitian_norm_triangle_inequality
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:34:54.918559+00:00
-- url     : https://prove2.me/submissions/a04b21c3-6fef-4579-b35e-45625212923e

import Mathlib
import Definitions.hex_82.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianNormTriangleInequality
import Mathlib
import Definitions.hex_a3.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianNormTriangleInequalityStatement
import Theorems.hex_c2.hex_96.Thm_GlobalTheory_posDef_herm_norm_triangle


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ComplexOrder
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (g : ℕ) (Hm : Matrix (Fin g) (Fin g) ℂ) (a b : Fin g → ℂ), Hm.PosDef → √(((a + b) ⬝ᵥ Hm.mulVec (star (a + b))).re) ≤ √((a ⬝ᵥ Hm.mulVec (star a)).re) + √((b ⬝ᵥ Hm.mulVec (star b)).re) := by
  first | exact @GlobalTheory.posDef_herm_norm_triangle | exact GlobalTheory.posDef_herm_norm_triangle | (intros; apply GlobalTheory.posDef_herm_norm_triangle <;> assumption)
end _root_.GlobalTheory.T
