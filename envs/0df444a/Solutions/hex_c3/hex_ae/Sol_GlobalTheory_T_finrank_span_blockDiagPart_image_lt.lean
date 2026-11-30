-- Prove2me | solution 1 for GlobalTheory.T.finrank_span_blockDiagPart_image_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T18:15:13.997845+00:00
-- url     : https://prove2.me/submissions/8c409d90-475b-42f4-9579-872b23f8b045

import Mathlib
import Definitions.hex_27.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FinrankSpanBlockDiagPartImageLt
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_a2.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FinrankSpanBlockDiagPartImageLtStatement
import Theorems.hex_79.hex_0c.Thm_GlobalTheory_ClassFin_finrank_span_blk_image_lt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Γ : Set (Matrix ι ι ℂ)) (e : Matrix ι ι ℚ) (a : Matrix ι ι ℂ), a ∈ Submodule.span ℂ Γ → a ≠ 0 → blk e a = 0 → Module.finrank ℂ (Submodule.span ℂ (blk e '' Γ)) < Module.finrank ℂ (Submodule.span ℂ Γ) := by
  first | exact @GlobalTheory.ClassFin.finrank_span_blk_image_lt | exact GlobalTheory.ClassFin.finrank_span_blk_image_lt | (intros; apply GlobalTheory.ClassFin.finrank_span_blk_image_lt <;> assumption)
end _root_.GlobalTheory.T
