-- Prove2me | Theorems.hex_17.hex_d4.Thm_GlobalTheory_Harm_map_pushLetters_Ha
-- name    : GlobalTheory.Harm.map_pushLetters_Ha
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:45:46.93025+00:00
-- url     : https://prove2.me/theorems/17d470e3-3705-42b7-a531-eb970ecab316
-- title:
--   Harm: map push Letters Ha
-- statement:
--   The Harm construction uses the map push Letters Ha property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/PushLettersIntCastOfIsHomogeneous.lean#L330-L341
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/PushLettersIntCastOfIsHomogeneous.lean#L330-L341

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
variable (c c')

theorem GlobalTheory.Harm.map_pushLetters_Ha {γ : GL (Fin n) E}
    (hγ : ∀ x y, herm 1 (γ.val *ᵥ x) (γ.val *ᵥ y) = herm 1 x y)
    (Λ : Submodule (𝓞 E) (Fin n → E)) :
    (Ha τ c c' Λ).map ((pushLetters p q τ γ.val).toLinearMap.restrictScalars (𝓞 K)) =
      Ha τ c c' (Λ.map (γ.val.mulVecLin.restrictScalars (𝓞 E))) := by sorry
