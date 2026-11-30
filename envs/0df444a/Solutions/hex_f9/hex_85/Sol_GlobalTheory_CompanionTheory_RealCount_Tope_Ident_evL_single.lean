-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RealCount.Tope.Ident.evL_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:10:58.253003+00:00
-- url     : https://prove2.me/submissions/5bf7f694-c32c-40a9-a74b-68c03a74abf3

import Mathlib
import Definitions.hex_62.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCliff
import Definitions.hex_84.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CPoly
import Definitions.hex_35.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonomialCoefficientComparison
import Definitions.hex_88.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightPolynomialTraceIdentity
import Theorems.hex_a8.hex_be.Thm_GlobalTheory_CompanionTheory_RealCount_Tope_Ident_chr_ofAdd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCount.Tope
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCount.Tope GlobalTheory.CompanionTheory.RealCount.Tope.Ident
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.RealCount.Tope.Ident
theorem _root_.solution (z : Fin n → ℂˣ) (μ : Fin n → ℤ) (c : ℂ) :
    evL z (AddMonoidAlgebra.single μ c) = c * ∏ a, ((z a : ℂ) ^ μ a) := by
  rw [evL, AddMonoidAlgebra.lift_single, chr_ofAdd, smul_eq_mul]
end GlobalTheory.CompanionTheory.RealCount.Tope.Ident
