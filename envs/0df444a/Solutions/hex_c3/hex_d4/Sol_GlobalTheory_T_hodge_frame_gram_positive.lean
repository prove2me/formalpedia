-- Prove2me | solution 1 for GlobalTheory.T.hodge_frame_gram_positive
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:31:05.625439+00:00
-- url     : https://prove2.me/submissions/fcb4779a-183d-4dae-8a42-d48fd25eb34d

import Mathlib
import Definitions.hex_25.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeFrameGramPositive
import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_92.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeFrameGramPositiveStatement
import Theorems.hex_f4.hex_37.Thm_GlobalTheory_isPosFrame_hodge_quot_and_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex ComplexConjugate GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram
open scoped ComplexOrder ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] (p q : ℕ) (U : Set (ι → ℂ))
    (ψ : (ι → ℂ) → Matrix (Fin q ⊕ Fin p) (Fin q ⊕ Fin p) ℂ) (a b : ℝ),
    IsHodgeFrame U ψ → 0 < a → 0 < b →
      IsPosFrame U (fun x => (a : ℂ) • quotGram (ψ x)) ∧ IsPosFrame U (fun x => (b : ℂ) • -subGram (ψ x)) := by
  first | exact @GlobalTheory.isPosFrame_hodge_quot_and_sub | exact GlobalTheory.isPosFrame_hodge_quot_and_sub | (intros; apply GlobalTheory.isPosFrame_hodge_quot_and_sub <;> assumption)
end _root_.GlobalTheory.T
