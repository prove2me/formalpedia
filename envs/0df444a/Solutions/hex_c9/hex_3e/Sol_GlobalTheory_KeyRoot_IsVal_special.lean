-- Prove2me | solution 1 for GlobalTheory.KeyRoot.IsVal.special
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:41:34.515908+00:00
-- url     : https://prove2.me/submissions/f38a71dd-5d45-4dd7-8d91-36c4a28b8ed3

import Mathlib
import Definitions.hex_21.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_KaRuleK
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_76.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyInNormalFormAndArchimedeanConstant
import Definitions.hex_c4.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MemNonzeroLocusConstMul
import Definitions.hex_43.hex_95.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ValueAtNormalForm
import Definitions.hex_ba.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyPBId
import Definitions.hex_7e.hex_68.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_StalkOfAppLEEq
import Definitions.hex_41.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DualNumberRingHomExt
import Definitions.hex_ee.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyPBRing
import Definitions.hex_33.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueFactorOfIsAlgClosed
import Definitions.hex_7c.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsRingHomComplexCompEqOfCountable
import Definitions.hex_ed.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LieBaseChange
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_IsSquareDeterminantComparison
import Definitions.hex_06.hex_93.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_PwIsoIsGen
import Definitions.hex_16.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomDescendsToSubfieldContainingFinset
import Definitions.hex_08.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveModel
import Definitions.hex_56.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsPullbackOfFpqcLeft
import Definitions.hex_da.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LbIsoDescendsToSubfieldContainingFinset
import Definitions.hex_f5.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_KeyPBOfKeyViaField
import Definitions.hex_4e.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsCommonCountable
import Theorems.hex_90.hex_bf.Thm_GlobalTheory_KeyRoot_exists_factor
import Theorems.hex_72.hex_64.Thm_P2M_GlobalTheory_KeyRoot_trans__17c0f4aba47b
import Theorems.hex_9e.hex_60.Thm_P2M_GlobalTheory_KeyRoot_cancel__0bb429e135ec
import Theorems.hex_8f.hex_6c.Thm_GlobalTheory_KeyRoot_nonempty_complex
import Theorems.hex_1b.hex_10.Thm_GlobalTheory_KeyRoot_IsVal_unique
import Theorems.hex_38.hex_2c.Thm_GlobalTheory_KeyRoot_exists_isValAt
import Theorems.hex_74.hex_c7.Thm_GlobalTheory_Cartier_SecMaps_unique
import Theorems.hex_ae.hex_31.Thm_GlobalTheory_KeyPow_exists_keyPB_ring
import Theorems.hex_65.hex_fb.Thm_GlobalTheory_KeyVia_Via_unique
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyPow GlobalTheory.KeyKa
noncomputable section
open GlobalTheory GlobalTheory.KeyRoot
variable {t : KeyIn ℂ → ℂ}
namespace GlobalTheory.KeyRoot
namespace IsVal
theorem _root_.solution (hD : Descent) (ht : InFamilies t) {R K : Type} [CommRing R] [IsDomain R] [IsLocalRing R]
    [IsPrincipalIdealRing R] [Field K] [CharZero K] {a : R →+* K} (ha : Function.Injective a) {x : KeyIn R}
    {xK : KeyIn K} (hx : KeyPB xK x a) {u : R} (h : IsVal t xK (a u)) : IsVal t x u := by
  have := a.charZero
  obtain ⟨R₀, _, _, x₀, _, hu, -, h₀⟩ := hD R x {u} (Set.countable_singleton u)
  let u₀ : R₀ := ⟨u, hu rfl⟩
  obtain ⟨k, j, _, -, e⟩ := exists_factor (a.comp R₀.subtype) ∅ Set.countable_empty
  obtain ⟨y, hy⟩ := exists_keyPB_ring x₀ j
  obtain ⟨u₁, hu₁⟩ := exists_isValAt ht k y
  have e₁ : a u = k.subtype u₁ := h.unique ⟨k, _, ‹_›, k.subtype, y, u₁, cancel' hy (trans' h₀ hx) e, hu₁, rfl⟩
  have hj : ∀ r, k.subtype (j r) = a r := fun r => congrArg (fun g : R₀ →+* K => g r) e
  obtain rfl : j u₀ = u₁ := k.subtype.injective ((hj u₀).trans e₁)
  have ij : Function.Injective j := fun r r' hr =>
    Subtype.ext (ha ((hj r).symm.trans ((congrArg k.subtype hr).trans (hj r'))))
  obtain ⟨s⟩ := nonempty_complex k
  obtain ⟨c, hc⟩ := exists_keyPB_ring y s
  exact ⟨R₀, _, ‹_›, R₀.subtype, x₀, u₀, h₀, fun f x' hx' => ht R₀ x₀ (s.comp j) f u₀ c x' (s.injective.comp ij)
    (trans' hy hc) hx' (hu₁ s c hc), rfl⟩
end IsVal
end GlobalTheory.KeyRoot
