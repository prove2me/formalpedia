-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RealCountG.DomA.bd_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T18:07:00.491393+00:00
-- url     : https://prove2.me/submissions/d9c5eb79-994e-466a-8863-23b0b14cce29

import Mathlib
import Definitions.hex_62.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCliff
import Definitions.hex_84.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CPoly
import Definitions.hex_b4.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominanceOfWeylCharacterCoeff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCount.Tope
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealCountG GlobalTheory.CompanionTheory.RealCountG.DomA
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.RealCountG.DomA
theorem _root_.solution (φ : (Fin n → ℤ) →+ ℤ) (m : Fin n → ℤ) (r : ℂ) :
    Bd φ (AddMonoidAlgebra.single m r) (φ m) := by
  classical
  intro ν hν
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hν
  by_cases h : m = ν
  · rw [h]
  · exact absurd (if_neg h) hν
end GlobalTheory.CompanionTheory.RealCountG.DomA
