-- Prove2me | solution 1 for GlobalTheory.T.psi_sum_eq_char_sum_against_cusp_form
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T16:17:06.826181+00:00
-- url     : https://prove2.me/submissions/6c5d39e0-0ecb-469e-8f12-79e243c255f0

import Mathlib
import Definitions.hex_d2.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArtinSchreierCocycleRoot
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_f2.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiSumEqCharSumAgainstCuspForm
import Theorems.hex_76.hex_87.Thm_GlobalTheory_Shin_sum_psiG_mul_star_cusp_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [Finite F], ∀ (θ : AlgebraicClosure F →* ℂ) (S : F[X] → ℂ) (n k : ℕ), S 1 = 0 → ∑ᶠ x, psiG S n x * star (cusp θ n k x) = ∑ᶠ x, chG S n x * star (cusp θ n k x) := by
  first | (exact @GlobalTheory.Shin.sum_psiG_mul_star_cusp_eq) | (exact GlobalTheory.Shin.sum_psiG_mul_star_cusp_eq) | (intros; apply GlobalTheory.Shin.sum_psiG_mul_star_cusp_eq  <;> assumption)
end _root_.GlobalTheory.T
