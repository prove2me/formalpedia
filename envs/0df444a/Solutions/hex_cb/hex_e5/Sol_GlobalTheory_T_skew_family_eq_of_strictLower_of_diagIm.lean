-- Prove2me | solution 1 for GlobalTheory.T.skew_family_eq_of_strictLower_of_diagIm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T23:04:24.941989+00:00
-- url     : https://prove2.me/submissions/d1634074-0afd-4892-a214-d38c1719535a

import Mathlib
import Definitions.hex_d9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewFamilyEqOfStrictLowerOfDiagIm
import Mathlib
import Definitions.hex_4b.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewFamilyEqOfStrictLowerOfDiagImStatement
import Theorems.hex_aa.hex_e2.Thm_GlobalTheory_skewFamily_eq_of_strictLower_of_diagIm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {ι : Type} [Fintype ι] {r : ℕ} (s : Fin r → ℝ), (∀ a, s a * s a = 1) → ∀ (Y Y' : ι × Fin r × Fin r → ℂ), (∀ τ a b, Y (τ, b, a) = -((s a * s b : ℝ) : ℂ) * conj (Y (τ, a, b))) → (∀ τ, ∑ a, Y (τ, a, a) = 0) → (∀ τ a b, Y' (τ, b, a) = -((s a * s b : ℝ) : ℂ) * conj (Y' (τ, a, b))) → (∀ τ, ∑ a, Y' (τ, a, a) = 0) → (∀ τ a b, b < a → Y (τ, a, b) = Y' (τ, a, b)) → (∀ τ (a : Fin r), (a : ℕ) + 1 < r → (Y (τ, a, a)).im = (Y' (τ, a, a)).im) → Y = Y' := by
  first | exact @GlobalTheory.skewFamily_eq_of_strictLower_of_diagIm | exact GlobalTheory.skewFamily_eq_of_strictLower_of_diagIm | (intros; apply GlobalTheory.skewFamily_eq_of_strictLower_of_diagIm <;> assumption)
end _root_.GlobalTheory.T
