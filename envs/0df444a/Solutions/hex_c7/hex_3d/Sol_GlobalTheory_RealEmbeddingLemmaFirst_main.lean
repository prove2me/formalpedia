-- Prove2me | solution 1 for GlobalTheory.RealEmbeddingLemmaFirst.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:34:42.362026+00:00
-- url     : https://prove2.me/submissions/e3205771-3329-4848-92f8-294f35eb6402

import Mathlib
import Definitions.hex_c5.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsMoreLast

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.RealEmbeddingLemmaFirst
namespace GlobalTheory.RealEmbeddingLemmaFirst
theorem _root_.solution : (let d1 : {m n : Type} → Matrix m n ℝ → Matrix m n ℂ := @(fun {m n : Type} (M : Matrix m n ℝ) ↦ Matrix.map M fun (t : ℝ) ↦ (↑t : ℂ)); ∀ {m n k : Type} [inst : Fintype n] (M : Matrix m n ℝ) (N : Matrix n k ℝ), d1 (M * N) = d1 M * d1 N) := by
  intro d1 m n k _ M N
  exact Matrix.map_mul (f := Complex.ofRealHom)
end GlobalTheory.RealEmbeddingLemmaFirst
