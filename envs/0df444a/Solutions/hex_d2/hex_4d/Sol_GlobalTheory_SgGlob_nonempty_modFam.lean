-- Prove2me | solution 1 for GlobalTheory.SgGlob.nonempty_modFam
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:54:37.444887+00:00
-- url     : https://prove2.me/submissions/5eec831d-3e7e-45ae-bf27-843ce552d727

import Mathlib
import Definitions.hex_6e.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PsiEDef
import Definitions.hex_e8.hex_21.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsHaarSplit
import Definitions.hex_7d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmData
import Definitions.hex_f9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NcardPrimesOverOfStabilizer
import Definitions.hex_6e.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FractionFieldToGenericStalkAlgebraMapEq
import Theorems.hex_6f.hex_81.Thm_GlobalTheory_LocSplit_nonempty_splitAt
import Theorems.hex_ea.hex_4f.Thm_GlobalTheory_LocalData_exists_locAt
import Theorems.hex_71.hex_6f.Thm_GlobalTheory_SgGlob_LocModel_exists_isUnitGen
import Theorems.hex_d3.hex_fc.Thm_GlobalTheory_SgGlob_LocModel_exists_model
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open ValuativeRel IsDedekindDomain NumberField ComplexConjugate Formalism.MainNotions.S.Loc
open scoped Classical
namespace GlobalTheory.SgGlob
section Inhabitant
theorem exists_modFam {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
    (hc : Formalism.BasicNotions.CMData F E) {g₁ g₂ : ℕ} (h₁ : g₁.Prime) (h₂ : g₂.Prime) (hne : g₁ ≠ g₂)
    (A : ∀ p : HeightOneSpectrum (𝓞 F), LocAt F E hc.sig p)
    (hA : ∀ p, (A p).split.isSome ↔ (resChar p = g₁ ∨ resChar p = g₂)) :
    ∃ X : ModFam F E hc.sig g₁ g₂, X.A = A := by
  choose θ t n h using fun p => LocModel.exists_isUnitGen hc (A p)
  choose M de h1 h2 h3 h4 h5 h6 h7 using fun p => LocModel.exists_model (A p) (h p)
  exact ⟨⟨hc.deg2, h₁, h₂, hne, A, M, h1, de, h2, h3, h4, h5, fun p => (h6 p).trans (hA p), h7⟩, rfl⟩
end Inhabitant
end GlobalTheory.SgGlob
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel IsDedekindDomain NumberField ComplexConjugate Formalism.MainNotions.S.Loc
open scoped Classical
open GlobalTheory GlobalTheory.SgGlob
theorem solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
    (hc : Formalism.BasicNotions.CMData F E) {g₁ g₂ : ℕ} (h₁ : g₁.Prime) (h₂ : g₂.Prime) (hne : g₁ ≠ g₂)
    (s₁ : ((Ideal.span {(g₁ : ℤ)}).primesOver (𝓞 E)).ncard = Module.finrank ℚ E)
    (s₂ : ((Ideal.span {(g₂ : ℤ)}).primesOver (𝓞 E)).ncard = Module.finrank ℚ E) :
    Nonempty (ModFam F E hc.sig g₁ g₂) := by
  have hs : hc.sig ≠ AlgHom.id F E := by
    intro h
    have hs : Function.Surjective (algebraMap F E) := fun a => (hc.fixed a).1 (DFunLike.congr_fun h a)
    have h1 : Module.finrank F E = 1 :=
      (LinearEquiv.ofBijective (Algebra.linearMap F E)
        ⟨(algebraMap F E).injective, hs⟩).finrank_eq.symm.trans (Module.finrank_self F)
    have := hc.deg2
    omega
  have h : ∀ p : HeightOneSpectrum (𝓞 F), ∃ A : LocAt F E hc.sig p,
      (A.split.isSome ↔ (resChar p = g₁ ∨ resChar p = g₂)) := by
    intro p
    obtain ⟨L, hL⟩ := GlobalTheory.LocalData.exists_locAt F E hc.sig hc.deg2 p
    by_cases hp : resChar p = g₁ ∨ resChar p = g₂
    · obtain ⟨S⟩ := GlobalTheory.LocSplit.nonempty_splitAt F E hc.sig hc.deg2 hs p L (by
        rcases hp with e | e <;> rw [e] <;> assumption)
      exact ⟨{ L with split := some S }, by simp [hp]⟩
    · exact ⟨L, by simp [hL, hp]⟩
  choose A hA using h
  obtain ⟨X, -⟩ := exists_modFam hc h₁ h₂ hne A hA
  exact ⟨X⟩
