-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RealCount.Tope.Ident.prod_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:10:22.577135+00:00
-- url     : https://prove2.me/submissions/7b2661a1-3cd9-4aaf-9908-ed7e3176a5a9

import Mathlib
import Definitions.hex_62.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCliff
import Definitions.hex_84.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CPoly
import Definitions.hex_35.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MonomialCoefficientComparison
import Definitions.hex_88.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightPolynomialTraceIdentity
import Theorems.hex_6f.hex_ac.Thm_GlobalTheory_CompanionTheory_RealCount_Tope_Ident_conj_eq_inv
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj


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
theorem _root_.solution (z : Fin n → ℂˣ) (hz : ∀ a, ‖(z a : ℂ)‖ = 1) :
    ∏ a, ∏ b, (1 + conj (z a : ℂ) / conj (z b : ℂ)) = ∏ a, ∏ b, (1 + (z a : ℂ) / z b) := by
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun b _ => Finset.prod_congr rfl fun a _ => ?_
  rw [conj_eq_inv (hz a), conj_eq_inv (hz b), inv_div_inv]
end GlobalTheory.CompanionTheory.RealCount.Tope.Ident
