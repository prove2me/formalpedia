-- Prove2me | solution 1 for OAI.SevenEighths.IdealCharacter.ofResidue_product
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-06T04:59:49.163365+00:00
-- url     : https://prove2.me/submissions/24cd8a88-60dc-4982-ba9f-f8f437087190

import Definitions.hex_23.hex_3a.Def_OAI_NumberTheory_DirichletL_ResidueCharacter
import Mathlib.RingTheory.PrincipalIdealDomain
import Definitions.hex_9b.hex_09.Def_OAI_NumberTheory_DirichletL_IdealCharacter
import Theorems.hex_5b.hex_f6.Thm_OAI_SevenEighths_IdealCharacter_ofResidue_bot
import Theorems.hex_72.hex_97.Thm_OAI_SevenEighths_IdealCharacter_ofResidue_span
import Theorems.hex_cb.hex_68.Thm_OAI_SevenEighths_CharacterTransport_pullback_apply
import Theorems.hex_5d.hex_84.Thm_OAI_SevenEighths_CharacterTransport_pullback_mul
import Theorems.hex_4b.hex_e4.Thm_OAI_SevenEighths_CharacterTransport_pullback_symm
import Theorems.hex_87.hex_07.Thm_OAI_SevenEighths_ConductorPresentation_quotientCharacter_mk
import Theorems.hex_a4.hex_ee.Thm_OAI_SevenEighths_ResidueCharacter_product_global_units
import Theorems.hex_40.hex_1f.Thm_OAI_SevenEighths_ResidueCharacter_product_mk
attribute [local simp] OAI.SevenEighths.CharacterTransport.pullback_apply
attribute [local simp] OAI.SevenEighths.CharacterTransport.pullback_mul
attribute [local simp] OAI.SevenEighths.CharacterTransport.pullback_symm
attribute [local simp] OAI.SevenEighths.ConductorPresentation.quotientCharacter_mk


attribute [local simp] OAI.SevenEighths.IdealCharacter.ofResidue_bot

set_option autoImplicit false
open OAI
open OAI.SevenEighths OAI.SevenEighths.IdealCharacter
open SevenEighths.FiniteFourier SevenEighths.FiniteConductor
open SevenEighths.ConductorPresentation
open Submodule.IsPrincipal
open scoped Classical
noncomputable section
variable {A : Type*} [CommRing A]
variable [IsDomain A] [IsPrincipalIdealRing A]
namespace OAI.SevenEighths.IdealCharacter
theorem _root_.solution (M N : Ideal A)
    (χ : MulChar (A ⧸ M) ℂ) (ψ : MulChar (A ⧸ N) ℂ)
    (hχ : UnitInvariant M χ) (hψ : UnitInvariant N ψ) (I : Ideal A) :
    ofResidue (M ⊓ N) (ResidueCharacter.product M N χ ψ)
        (ResidueCharacter.product_global_units M N χ ψ hχ hψ) I =
      ofResidue M χ hχ I * ofResidue N ψ hψ I := by
  by_cases hI : I = ⊥
  · simp only [hI, ofResidue_bot, mul_zero]
  · have hg : generator I ≠ 0 := fun h => hI ((eq_bot_iff_generator_eq_zero I).mpr h)
    conv_lhs => rw [← Ideal.span_singleton_generator I]
    rw [ofResidue_span _ _ _ hg, ResidueCharacter.product_mk]
    rw [← ofResidue_span M χ hχ hg, ← ofResidue_span N ψ hψ hg,
      Ideal.span_singleton_generator]
end OAI.SevenEighths.IdealCharacter
