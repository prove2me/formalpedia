-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RealCount.LemmaH.ex_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:07:00.478865+00:00
-- url     : https://prove2.me/submissions/c7310b73-22e8-48dd-8a80-d5f3f41e196f

import Definitions.hex_62.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCliff
import Definitions.hex_2d.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantEqOfNormGe
import Theorems.hex_a3.hex_b1.Thm_GlobalTheory_CompanionTheory_RealCount_LemmaH_ex_mk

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
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCount.LemmaH
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.RealCount.LemmaH
theorem _root_.solution (f : Fin n → ℝ) (a : Fin n) : ex f (a : ℕ) = f a := by
  rw [ex_mk f a.2]
end GlobalTheory.CompanionTheory.RealCount.LemmaH
