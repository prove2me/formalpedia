-- Prove2me | solution 1 for GlobalTheory.T.swap_polynomial_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T12:10:23.732412+00:00
-- url     : https://prove2.me/submissions/10746fa3-1b26-4fc7-90fa-03d8198aa036

import Mathlib
import Definitions.hex_22.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapPolynomialIdentity
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_16.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OddHarmZero
import Definitions.hex_2c.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapPolynomialIdentityStatement
import Theorems.hex_89.hex_1a.Thm_GlobalTheory_AbLaw_CechOne_IsCocycle_swap
import Theorems.hex_39.hex_34.Thm_GlobalTheory_BlockPoint_swapPol_polar
import Theorems.hex_eb.hex_6f.Thm_GlobalTheory_IsSymplecticBasisOfType_swap
import Theorems.hex_9f.hex_b1.Thm_GlobalTheory_IsSymplecticBasis_swap
import Theorems.hex_90.hex_96.Thm_GlobalTheory_IsSymplecticFamily_swap
import Theorems.hex_b3.hex_85.Thm_GlobalTheory_SqZero_IsAway_swap
import Theorems.hex_05.hex_23.Thm_GlobalTheory_ThetaTranslate_IsPhiTranslate_lin
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CovTest GlobalTheory.ArInt GlobalTheory.BlockPoint
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (x y : κ), x ≠ y → ∀ (D : ℕ) (Φ Ψ : MvPolynomial κ ℝ →ₗ[ℝ] ℝ), (∀ (P : MvPolynomial κ ℝ) (d : ℕ), d ≠ D + 1 → P.IsHomogeneous d → Φ P = 0) → (∀ (P : MvPolynomial κ ℝ) (d : ℕ), d ≠ D → P.IsHomogeneous d → Ψ P = 0) → (∀ n : κ → ℤ, Φ (lin (fun z => (n z : ℝ)) ^ (D + 1)) + Φ (lin (fun z => (n (Equiv.swap x y z) : ℝ)) ^ (D + 1)) = Ψ (swapPol swapG D x y n)) → ∀ (k : ℕ) (M : MvPolynomial κ ℝ), Φ ((MvPolynomial.X y - MvPolynomial.X x) ^ (2 * k) * mid x y M) = oddHarm k * Ψ ((MvPolynomial.X y - MvPolynomial.X x) ^ (2 * k - 1) * mid x y M) := by
  first | exact @GlobalTheory.BlockPoint.swapPol_polar | exact GlobalTheory.BlockPoint.swapPol_polar | (intros; apply GlobalTheory.BlockPoint.swapPol_polar <;> assumption)
end _root_.GlobalTheory.T
