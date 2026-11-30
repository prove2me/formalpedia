-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.QuotModel.isScaled_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:54:32.964584+00:00
-- url     : https://prove2.me/submissions/a8701d47-75de-4930-bc9a-91c4ab81aadf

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
theorem _root_.solution {x : (Σ k, ι k) → Ω} {u c : Ω} {a : K → ℤ} {A A'}
    (hA : IsLine o x u a A) (hA' : IsLine o x (c * u) a A') : IsScaled x c A A' := by
  intro s hs v
  rw [hA' s hs]
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact ⟨_, (hA s hs _).2 ⟨r, hr, rfl⟩, by rw [smul_eq_mul]; ring⟩
  · rintro ⟨e, he, rfl⟩
    obtain ⟨r, hr, rfl⟩ := (hA s hs _).1 he
    exact ⟨r, hr, by rw [smul_eq_mul]; ring⟩
end GlobalTheory.CompanionTheory.Ar.Num.QuotModel
