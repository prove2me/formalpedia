-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RealCountG.DomA.Bd.smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T18:13:57.717885+00:00
-- url     : https://prove2.me/submissions/a7c01ba9-597a-447a-b5ea-d7c874d98cb8

import Mathlib
import Definitions.hex_62.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCliff
import Definitions.hex_84.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CPoly
import Definitions.hex_b4.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominanceOfWeylCharacterCoeff
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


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
namespace Bd
theorem _root_.solution {φ : (Fin n → ℤ) →+ ℤ} {f : LP n} {B : ℤ} (c : ℂ) (hf : Bd φ f B) : Bd φ (c • f) B := by
  intro ν hν
  rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul] at hν
  exact hf ν (right_ne_zero_of_mul hν)
end Bd
end GlobalTheory.CompanionTheory.RealCountG.DomA
