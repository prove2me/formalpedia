-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.QuotModel.pow_add_smul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:55:07.434497+00:00
-- url     : https://prove2.me/submissions/cdd6d029-3208-4bcd-852d-a492e8ec91eb

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_38.hex_f6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsLatFamilyLineFamZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.QuotModel
open ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles GlobalTheory.CompanionTheory.Ar.Num
variable {o : Type*} [CommRing o] {Ω : Type*} [Field Ω] [Algebra o Ω]
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {V V₁ V₂ : Type*} [AddCommGroup V] [Module Ω V] [AddCommGroup V₁] [Module Ω V₁]
  [AddCommGroup V₂] [Module Ω V₂]
namespace GlobalTheory.CompanionTheory.Ar.Num.QuotModel
theorem _root_.solution {x : (Σ k, ι k) → Ω} {A : (∀ k, ι k) → AddSubgroup V}
    (hA : IsLatFamily o x A) {s t : ∀ k, ι k} (ht : mseg x t ≠ 0) {v : V} {m : ℕ} (n : ℕ)
    (h : (mseg x s / mseg x t) ^ m • v ∈ A t) : (mseg x s / mseg x t) ^ (n + m) • v ∈ A t := by
  rw [pow_add, mul_smul]
  exact hA.1 t ht _ (pow_mem (div_mem_chartRing _ _ _) _) _ h
end GlobalTheory.CompanionTheory.Ar.Num.QuotModel
