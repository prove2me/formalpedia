-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.GenModel.ne_zero_of_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:08:45.022437+00:00
-- url     : https://prove2.me/submissions/f88513cd-d297-4eb5-b4d2-ab0fcadc07bb

import Mathlib
import Definitions.hex_8e.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsLineGenOn
import Definitions.hex_9c.hex_4b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_InjectiveOfIsCptGen
import Definitions.hex_85.hex_8b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_UnitAtOfIsLineGenOn
import Theorems.hex_77.hex_2d.Thm_GlobalTheory_CompanionTheory_Ar_Flat_GenModel_wedge_of_frame
import Theorems.hex_7b.hex_a6.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Flat_GenModel__Multi_ne_zero_f878408ea17c

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.GenModel
open AlgebraicGeometry CategoryTheory
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {E : Type} [AddCommGroup E] [Module Ω E]
  {ξ : Spec (CommRingCat.of Ω) ⟶ X}
namespace GlobalTheory.CompanionTheory.Ar.Flat.GenModel
theorem _root_.solution {A B : Lat ξ E} {p q : ℕ} {a : ⋀[Ω]^p E} {b : ⋀[Ω]^q E} {x : Cpt ξ} {f : Ω}
    {e : Fin p → E} (he : A.IsFrameAt e x) (h : IsCoeffAt A B p q a b x f) : a ≠ 0 := by
  rintro rfl
  obtain ⟨α, β, hα, -, hA, -, -⟩ := h
  rw [wedge_of_frame he, smul_zero] at hA
  have hmem : exteriorPower.ιMulti Ω p e ∈ Submodule.span (regAt ξ x) {(0 : ⋀[Ω]^p E)} := by
    rw [← hA]
    exact Submodule.mem_span_singleton_self _
  rw [Submodule.span_singleton_eq_bot.2 rfl, Submodule.mem_bot] at hmem
  exact ιMulti_ne_zero he.1 hmem
end GlobalTheory.CompanionTheory.Ar.Flat.GenModel
