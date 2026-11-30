-- Prove2me | solution 1 for GlobalTheory.ChernWeight.lineGram_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:13:13.033764+00:00
-- url     : https://prove2.me/submissions/75674e1c-34a5-40e0-8d63-6e09a34f50d4

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_07.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineGramCurvatureAllFormula
import Theorems.hex_2d.hex_1b.Thm_GlobalTheory_ChernWeight_adaptedGram_posDef
import Theorems.hex_c9.hex_2e.Thm_GlobalTheory_HermFrame_posDef_gradedGram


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
open Filter Topology
open GlobalTheory GlobalTheory.ChernWeight
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] {ι : Type} [Fintype ι] {n : ℕ}
namespace GlobalTheory.ChernWeight
theorem _root_.solution {U : Set (ι → ℂ)} {H : (ι → ℂ) → Matrix (Fin n) (Fin n) ℂ} {Y : Set E}
    {π : E → ι → ℂ} {A : E → Matrix (Fin n) (Fin n) ℂ} (hH : IsPosFrame U H)
    (hA : IsFlagFamily Y U π A) {y : E} (hy : y ∈ Y) (i : Fin n) :
    0 < (lineGram H π A i y () ()).re ∧
      lineGram H π A i y () () = ((lineGram H π A i y () ()).re : ℂ) := by
  have h := (posDef_gradedGram (adaptedGram_posDef hH hA hy) i).diag_pos (i := ())
  rw [Complex.lt_def] at h
  exact ⟨h.1, Complex.ext (by rw [ofReal_re]) (by rw [ofReal_im]; exact h.2.symm)⟩
end GlobalTheory.ChernWeight
