-- Prove2me | solution 1 for GlobalTheory.T.unitary_lie_algebra_spanned
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T22:38:35.7751+00:00
-- url     : https://prove2.me/submissions/ead779a0-8384-4976-bc6e-40ad313c490d

import Mathlib
import Definitions.hex_80.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLieAlgebraSpanned
import Mathlib
import Definitions.hex_0c.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLieAlgebraSpannedStatement
import Theorems.hex_3e.hex_ec.Thm_GlobalTheory_TracelessSkewSpan_mem_span_of_linearIndependent


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ), A.det ≠ 0 → ∀ v : Fin (r ^ 2 - 1) → Matrix (Fin r) (Fin r) ℂ, LinearIndependent ℝ v → (∀ i, (v i)ᵀ * A + A * (v i).map (starRingEnd ℂ) = 0 ∧ (v i).trace = 0) → ∀ Y : Matrix (Fin r) (Fin r) ℂ, Yᵀ * A + A * Y.map (starRingEnd ℂ) = 0 → Y.trace = 0 → Y ∈ Submodule.span ℝ (Set.range v) := by
  first | exact @GlobalTheory.TracelessSkewSpan.mem_span_of_linearIndependent | exact GlobalTheory.TracelessSkewSpan.mem_span_of_linearIndependent | (intros; apply GlobalTheory.TracelessSkewSpan.mem_span_of_linearIndependent <;> assumption)
end _root_.GlobalTheory.T
