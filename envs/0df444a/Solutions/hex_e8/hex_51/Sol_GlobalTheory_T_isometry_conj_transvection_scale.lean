-- Prove2me | solution 1 for GlobalTheory.T.isometry_conj_transvection_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-10T04:47:15.065168+00:00
-- url     : https://prove2.me/submissions/b9df4117-2917-49dd-a8c6-691b8855d675

import Mathlib
import Definitions.hex_50.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsometryConjTransvectionScale
import Mathlib
import Definitions.hex_a8.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OneAddSmulVecMulVecMulVec
import Definitions.hex_8c.hex_58.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsometryConjTransvectionScaleStatement
import Theorems.hex_72.hex_a8.Thm_GlobalTheory_UnipKill_mul_transvMat_of_scale


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.FD NumberField GlobalTheory.UnipKill
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (N : ℕ) (G g : Matrix (Fin N) (Fin N) E) (ξ : Fin N → E) (ε : E), IsIsom G g → g.mulVec ξ = ε • ξ → cc ε = ε → ε ≠ 0 → ∀ α : E, g * transvMat G ξ α = transvMat G ξ (ε ^ 2 * α) * g := by
  first | exact @GlobalTheory.UnipKill.mul_transvMat_of_scale | exact GlobalTheory.UnipKill.mul_transvMat_of_scale | (intros; apply GlobalTheory.UnipKill.mul_transvMat_of_scale <;> assumption)
end _root_.GlobalTheory.T
