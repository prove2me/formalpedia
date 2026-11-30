-- Prove2me | solution 1 for GlobalTheory.FlagFrame.gsFrame_col
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:03:47.751165+00:00
-- url     : https://prove2.me/submissions/b79cbc7f-4043-44e0-af91-84d7fb51896b

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_6b.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryFlagFrameExists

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
noncomputable section
open GlobalTheory GlobalTheory.FlagFrame
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] {ι : Type} [Fintype ι] {n : ℕ}
namespace GlobalTheory.FlagFrame
theorem _root_.solution (H : (ι → ℂ) → Matrix (Fin n) (Fin n) ℂ) (π : E → ι → ℂ)
    (A : E → Matrix (Fin n) (Fin n) ℂ) (y : E) (i : Fin n) :
    (fun a => gsFrame H π A y a i) =
      (((√(gradedGram (adaptedGram H π A y) i () ()).re)⁻¹ : ℝ) : ℂ) •
        (A y *ᵥ gsVec (adaptedGram H π A y) i) := by
  ext a; rfl
end GlobalTheory.FlagFrame
