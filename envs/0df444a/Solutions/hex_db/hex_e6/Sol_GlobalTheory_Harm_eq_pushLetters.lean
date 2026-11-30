-- Prove2me | solution 1 for GlobalTheory.Harm.eq_pushLetters
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T06:28:00.091055+00:00
-- url     : https://prove2.me/submissions/7a8f0004-f43a-4a4e-9e34-9c5a02050049

import Mathlib
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsMemRowHighestTotalDegreeEqTwo
import Definitions.hex_35.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PushLettersIntCastOfIsHomogeneous
import Theorems.hex_f2.hex_2a.Thm_GlobalTheory_Harm_ccHom_apply
import Theorems.hex_66.hex_a1.Thm_GlobalTheory_Harm_pushLetters_xForm
import Theorems.hex_95.hex_d2.Thm_GlobalTheory_Harm_pushLetters_yForm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix NumberField
open ReciprocityTheory.ChartRestriction.G.FD (cc herm)
open GlobalTheory GlobalTheory.Harm
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {K : Type*} [Field K]
  {T : Type*} {p q n : ℕ}
variable (τ : T → E →+* K) {c : T → Fin p → ℕ} {c' : T → Fin q → ℕ}
  {Λ Λ' : Submodule (𝓞 E) (Fin n → E)} {P : Poly K T p q (Fin n)}
namespace GlobalTheory.Harm
theorem _root_.solution (A : Matrix (Fin n) (Fin n) E)
    (F : Poly K T p q (Fin n) →ₐ[K] Poly K T p q (Fin n))
    (hx : ∀ t a (v : Fin n → E), F (xForm t a fun k => τ t (v k)) =
      xForm t a fun k => τ t ((A *ᵥ v) k))
    (hy : ∀ t b (v : Fin n → E), F (yForm t b fun k => τ t (cc (v k))) =
      yForm t b fun k => τ t (cc ((A *ᵥ v) k))) : F = pushLetters p q τ A := by
  refine MvPolynomial.algHom_ext fun ⟨t, r, k⟩ => ?_
  have h₁ : (fun l => τ t ((Pi.single k 1 : Fin n → E) l)) = Pi.single k 1 := by
    funext l; simp [Pi.single_apply, apply_ite (τ t)]
  have h₂ : (fun l => τ t (cc ((Pi.single k 1 : Fin n → E) l))) = Pi.single k 1 := by
    funext l; rw [← ccHom_apply]; by_cases h : l = k <;> simp [h]
  rcases r with a | b
  · rw [← xForm_single, ← h₁, hx, pushLetters_xForm]
  · rw [← yForm_single, ← h₂, hy, pushLetters_yForm]
end GlobalTheory.Harm
