-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.GenModel.unitAt_div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:14:58.495608+00:00
-- url     : https://prove2.me/submissions/42eb2f13-153c-44bb-b39a-fad995d57587

import Mathlib
import Definitions.hex_8e.hex_5d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsLineGenOn
import Definitions.hex_9c.hex_4b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_InjectiveOfIsCptGen
import Definitions.hex_85.hex_8b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_UnitAtOfIsLineGenOn
import Theorems.hex_69.hex_95.Thm_GlobalTheory_CompanionTheory_Ar_Flat_GenModel_unit_of_span_eq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Flat.GenModel
open AlgebraicGeometry CategoryTheory
section General
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {E : Type} [AddCommGroup E] [Module Ω E]
  {ξ : Spec (CommRingCat.of Ω) ⟶ X}
private theorem div_mem_reg_at_of_is_coeff_at {A B : Lat ξ E} {p q : ℕ} {a : ⋀[Ω]^p E} {b : ⋀[Ω]^q E} {x : Cpt ξ}
    {f f' : Ω} (ha : a ≠ 0) (hb : b ≠ 0) (h : IsCoeffAt A B p q a b x f)
    (h' : IsCoeffAt A B p q a b x f') : f / f' ∈ regAt ξ x := by
  obtain ⟨α, β, hα, hβ, hA, hB, e1⟩ := h
  obtain ⟨α', β', hα', hβ', hA', hB', e2⟩ := h'
  obtain ⟨u', hu'⟩ := unit_of_span_eq ha (hA'.symm.trans hA)
  obtain ⟨v, hv⟩ := unit_of_span_eq hb (hB.symm.trans hB')
  have hf' : f' ≠ 0 := by
    rintro rfl
    exact hβ' (by rw [← e2, zero_mul])
  have key : f = (v : Ω) * u' * f' := by
    apply mul_right_cancel₀ hα
    linear_combination e1 + hv - (v : Ω) * e2 + (v : Ω) * f' * hu'
  rw [key, mul_div_assoc, div_self hf', mul_one]
  exact mul_mem v.2 u'.2
end General
section Int
open CptModel
end Int
end GlobalTheory.CompanionTheory.Ar.Flat.GenModel
end
end

set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.GenModel
open AlgebraicGeometry CategoryTheory
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {E : Type} [AddCommGroup E] [Module Ω E]
  {ξ : Spec (CommRingCat.of Ω) ⟶ X}
namespace GlobalTheory.CompanionTheory.Ar.Flat.GenModel
theorem _root_.solution {A B : Lat ξ E} {p q : ℕ} {a : ⋀[Ω]^p E} {b : ⋀[Ω]^q E} {x : Cpt ξ} {f f' : Ω}
    (ha : a ≠ 0) (hb : b ≠ 0) (h : IsCoeffAt A B p q a b x f) (h' : IsCoeffAt A B p q a b x f') :
    unitAt ξ x (f / f') := by
  have hf : f ≠ 0 := by
    obtain ⟨α, β, -, hβ, -, -, e1⟩ := h
    rintro rfl
    exact hβ (by rw [← e1, zero_mul])
  have hf' : f' ≠ 0 := by
    obtain ⟨α, β, -, hβ, -, -, e1⟩ := h'
    rintro rfl
    exact hβ (by rw [← e1, zero_mul])
  refine ⟨div_ne_zero hf hf', div_mem_reg_at_of_is_coeff_at ha hb h h', ?_⟩
  rw [inv_div]
  exact div_mem_reg_at_of_is_coeff_at ha hb h' h
end GlobalTheory.CompanionTheory.Ar.Flat.GenModel
