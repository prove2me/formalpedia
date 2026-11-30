-- Prove2me | solution 1 for GlobalTheory.T.rho_factorial_product_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:31:39.047078+00:00
-- url     : https://prove2.me/submissions/b49a3dcd-fb7c-45c2-ac96-b53de7cee299

import Mathlib
import Definitions.hex_fa.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RhoFactorialProductEq
import Mathlib
import Definitions.hex_74.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IsChainFirst
import Definitions.hex_1f.hex_64.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RhoFactorialProductEqStatement
import Theorems.hex_ee.hex_5b.Thm_GlobalTheory_CompanionTheory_Ar_Top_FlDeg_prod_rhoM_factorial


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.FlDeg
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] (N : ℕ), ∏ p, (((rhoM Ψ N) p).factorial : ℝ) = ∏ _τ : Ψ, ∏ i : Fin N, ∏ k : Fin N, (if i < k then ((k : ℝ) - (i : ℝ)) else 1) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Top.FlDeg.prod_rhoM_factorial | exact GlobalTheory.CompanionTheory.Ar.Top.FlDeg.prod_rhoM_factorial | (intros; apply GlobalTheory.CompanionTheory.Ar.Top.FlDeg.prod_rhoM_factorial <;> assumption)
end _root_.GlobalTheory.T
