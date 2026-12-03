-- Prove2me | solution 1 for GlobalTheory.KeyKa.ConnFamTest.exists_value
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T07:45:00.134641+00:00
-- url     : https://prove2.me/submissions/afdfcb80-f4ea-461c-ab7a-13e2b228c0e5

import Mathlib
import Definitions.hex_21.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_KaRuleK
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_8f.hex_ef.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_IsLocalModelOfIntegral
import Definitions.hex_7e.hex_68.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_StalkOfAppLEEq
import Definitions.hex_43.hex_95.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ValueAtNormalForm
import Definitions.hex_c4.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MemNonzeroLocusConstMul
import Definitions.hex_6b.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyPBPair
import Definitions.hex_b3.hex_b9.Def_Development_AbelianVarietyTheory_Statements_FundamentalDomains_AtOfNumberField
import Theorems.hex_63.hex_ad.Thm_GlobalTheory_KeyCancel_keyPB_cancel
import Theorems.hex_02.hex_63.Thm_GlobalTheory_KeyNormalExists_exists_normalAt
import Theorems.hex_ae.hex_31.Thm_GlobalTheory_KeyPow_exists_keyPB_ring
import Theorems.hex_83.hex_50.Thm_GlobalTheory_KeyPow_keyRule_one_of_keyFormula
import Theorems.hex_de.hex_87.Thm_GlobalTheory_KeyPow_value_at_normalForm
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyPow
noncomputable section
open GlobalTheory GlobalTheory.KeyKa
open GlobalTheory.KeyKa.ConnFamTest
namespace GlobalTheory.KeyKa.ConnFamTest
theorem _root_.solution (hK : KeyFormula) (hU : ThetaUnifAV) {k S : Type} [Field k] [NumberField k] [CommRing S]
    [Algebra k S] (y : KeyIn S) (s₀ : S →ₐ[k] k) : ∃ t₀ : k, t₀ ≠ 0 ∧
    ∀ (e : k →+* ℂ) (x₀ : KeyIn ℂ), KeyPB x₀ y (e.comp s₀.toRingHom) →
      (∃ (τ M : Matrix (Fin x₀.P.g) (Fin x₀.P.g) ℂ) (a b : Fin x₀.P.g → ℂ) (c : ℂ),
        charHalf _ a b ∧ c ≠ 0 ∧ NormalAt x₀ τ M a b c ∧ e t₀ = M.det ^ 4 / c ^ 8) := by
  obtain ⟨κ, hH, hF, -, hN⟩ := keyRule_one_of_keyFormula hK
  obtain ⟨y₀, hy₀⟩ := exists_keyPB_ring y s₀.toRingHom
  refine ⟨κ k y₀, (κ k y₀).ne_zero, fun e x₀ hx => ?_⟩
  obtain ⟨⟨τ, M, a, b, c, hab, hc, hM, h⟩, -⟩ := KeyNormalExists.exists_normalAt hU x₀
  refine ⟨τ, M, a, b, c, hab, hc, h, ?_⟩
  rw [← hF k ℂ e y₀ x₀ y₀.g_pos (KeyCancel.keyPB_cancel _ _ _ y y₀ x₀ _ _ hy₀ hx)]
  refine (value_at_normalForm (fun _ => 1) 1 (κ ℂ) x₀.P.g a b x₀.g_pos (hH ℂ) ?_ x₀ rfl τ M c hc hM h).trans (pow_one _)
  intro x hg τ' hx'
  exact hN x τ' _ _ x.g_pos ⟨fun i => hab.1 _, fun i => hab.2 _⟩ hx'
end GlobalTheory.KeyKa.ConnFamTest
