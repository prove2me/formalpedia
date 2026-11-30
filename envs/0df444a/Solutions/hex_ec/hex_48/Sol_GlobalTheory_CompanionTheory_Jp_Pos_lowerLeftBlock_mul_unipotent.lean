-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Jp.Pos.lowerLeftBlock_mul_unipotent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:00:36.496679+00:00
-- url     : https://prove2.me/submissions/ea6f166b-a14e-40eb-bcb5-f346e4e906b6

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_bd.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PositivityStatement

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp GlobalTheory.CompanionTheory.Jp.Pos
variable {k : Type} [Field k] [Fintype k] {n : ℕ}
namespace GlobalTheory.CompanionTheory.Jp.Pos
theorem _root_.solution (g : GL (Ix n) k) (Y : Matrix (Fin n) (Fin n) k) :
    lowerLeftBlock (g * nU Y) = lowerLeftBlock g := by
  have key : ∀ A B C D : Matrix (Fin n) (Fin n) k,
      (fromBlocks A B C D * fromBlocks 1 Y 0 1).toBlocks₂₁ = C := by
    intro A B C D
    simp [fromBlocks_multiply]
  have := key g.1.toBlocks₁₁ g.1.toBlocks₁₂ g.1.toBlocks₂₁ g.1.toBlocks₂₂
  rw [fromBlocks_toBlocks] at this
  exact this
end GlobalTheory.CompanionTheory.Jp.Pos
