-- Prove2me | Theorems.hex_0a.hex_ee.Thm_GlobalTheory_Harm_pow_zsmul_Ha_of_isCoprime
-- name    : GlobalTheory.Harm.pow_zsmul_Ha_of_isCoprime
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T01:02:37.054435+00:00
-- url     : https://prove2.me/theorems/0aeea98b-ed9f-4868-bc75-e21e4ae98f64
-- title:
--   Harm: pow zsmul Ha of is Coprime
-- statement:
--   The Harm construction uses the pow zsmul Ha of is Coprime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/PushLettersIntCastOfIsHomogeneous.lean#L548-L555
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/PushLettersIntCastOfIsHomogeneous.lean#L548-L555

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
omit [NumberField K]
variable (c c')

theorem GlobalTheory.Harm.pow_zsmul_Ha_of_isCoprime {ℓ M : ℤ} (hM : IsCoprime M ℓ) (h : ∀ v ∈ Λ, M • v ∈ Λ')
    (h' : ∀ v ∈ Λ', M • v ∈ Λ) :
    IsCoprime (M ^ typeDegree c c') ℓ ∧
      (∀ P ∈ Ha τ c c' Λ, M ^ typeDegree c c' • P ∈ Ha τ c c' Λ') ∧
      ∀ P ∈ Ha τ c c' Λ', M ^ typeDegree c c' • P ∈ Ha τ c c' Λ := by sorry
