-- Prove2me | Theorems.hex_0e.hex_72.Thm_GlobalTheory_Harm_integral_harmonic_on_lattice
-- name    : GlobalTheory.Harm.integral_harmonic_on_lattice
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:02:04.803276+00:00
-- url     : https://prove2.me/theorems/0e72bbd1-78ba-4f1b-b95c-9545d6d96d14
-- title:
--   Harm: integral harmonic on lattice
-- statement:
--   The Harm construction uses the integral harmonic on lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/PushLettersIntCastOfIsHomogeneous.lean#L559-L590
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/PushLettersIntCastOfIsHomogeneous.lean#L559-L590

import Mathlib
import Definitions.hex_b0.hex_49.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_Signature
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsMemRowHighestTotalDegreeEqTwo
import Definitions.hex_35.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PushLettersIntCastOfIsHomogeneous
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
variable [NumberField K]
variable [Fintype T]
variable (c c' Λ)

theorem GlobalTheory.Harm.integral_harmonic_on_lattice (hfg : Λ.FG)
    (hspan : Submodule.span E (Λ : Set (Fin n → E)) = ⊤) :
    (∀ (e : T → Fin p → Fin n → E) (f : T → Fin q → Fin n → E), (∀ t a, e t a ∈ Λ) →
      (∀ t b, f t b ∈ Λ) → (∀ t a b, herm 1 (e t a) (f t b) = 0) →
      minorProd c c' (fun t a k => τ t (e t a k)) (fun t b k => τ t (cc (f t b k))) ∈
        Ha τ c c' Λ) ∧
    ((Ha τ c c' Λ).FG ∧
      Submodule.span K (Ha τ c c' Λ : Set (Poly K T p q (Fin n))) = rowHighest K c c') ∧
    ((∀ P, P ∈ symO p q τ (Submodule.pi Set.univ fun _ : Fin n => (1 : Submodule (𝓞 E) E)) ↔
        ∀ m, IsIntegral ℤ (coeff m P)) ∧
      Ha τ c c' (Submodule.pi Set.univ fun _ : Fin n => (1 : Submodule (𝓞 E) E)) =
        Submodule.span (𝓞 K) (MvPolynomial.map (Int.castRingHom K) ''
          (rowHighest ℤ (κ := Fin n) c c' : Set (Poly ℤ T p q (Fin n))))) ∧
    (∀ γ : GL (Fin n) E, (∀ x y, herm 1 (γ.val *ᵥ x) (γ.val *ᵥ y) = herm 1 x y) →
      ∀ F, F = colAct K T p q (Fin n)
          (fun t => Matrix.GeneralLinearGroup.map ((τ t).comp (ccHom E)) γ) →
        (∀ t a (v : Fin n → E),
          F (xForm t a fun k => τ t (v k)) = xForm t a fun k => τ t ((γ.val *ᵥ v) k)) ∧
        (∀ t b (v : Fin n → E),
          F (yForm t b fun k => τ t (cc (v k))) = yForm t b fun k => τ t (cc ((γ.val *ᵥ v) k))) ∧
        (∀ P, F P ∈ rowHighest K c c' ↔ P ∈ rowHighest K c c') ∧
        F '' (Ha τ c c' Λ : Set (Poly K T p q (Fin n))) =
          Ha τ c c' (Λ.map (γ.val.mulVecLin.restrictScalars (𝓞 E)))) ∧
    ∀ (Λ' : Submodule (𝓞 E) (Fin n → E)) (M : ℤ), (∀ v ∈ Λ, M • v ∈ Λ') →
      ∀ P ∈ Ha τ c c' Λ, M ^ typeDegree c c' • P ∈ Ha τ c c' Λ' := by sorry
