-- Prove2me | Theorems.hex_09.hex_d5.Thm_GlobalTheory_GlobalModel_exists_map_to_base
-- name    : GlobalTheory.GlobalModel.exists_map_to_base
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T20:07:06.358081+00:00
-- url     : https://prove2.me/theorems/09d5ba60-15f0-5500-b2fd-31f0db406c19
-- title:
--   Global Model: exists map to base
-- statement:
--   The Global Model construction uses the exists map to base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsGlobalModelOfLocalModels.lean#L102-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsGlobalModelOfLocalModels.lean#L102-L147

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_92.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_AuxiliaryInertOddPrime
import Definitions.hex_c4.hex_6b.Def_Development_AbelianVarietyTheory_Statements_HeckeInFamilies_GenericMemChart
import Definitions.hex_36.hex_49.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsReducedIsNormalSchemeIsLocallyNoetherianOfSmoo
import Definitions.hex_13.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelMapFiniteEtaleSurjective
import Definitions.hex_a3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjPull
import Definitions.hex_8e.hex_86.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CmModelCoefficientSubringDedekindCompatibleEmbedStatement
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CmModelCoefficientInclusionsEtaleOpenImmersionStatement
import Definitions.hex_58.hex_08.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CoefficientFieldIntegersDedekindFractionFieldStatement
import Definitions.hex_b8.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PrimeToPartLevelExistsUniqueMonoStatement
import Definitions.hex_4a.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsNormalModelAboveFiniteCoverStatement
import Definitions.hex_80.hex_94.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsFiniteEtaleSurjectiveLevelMapStatement
import Definitions.hex_00.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ModelFiniteOverModuliModelDescendsStatement
import Definitions.hex_a5.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ModelDominatedOfMapToBaseModelStatement
import Definitions.hex_e9.hex_81.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsModelDominatingModelsOnOpenCoverStatement
import Definitions.hex_f3.hex_12.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGlobalModelOfLocalModels
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct Pointwise
open GlobalTheory.Models
open GlobalTheory GlobalTheory.GlobalModel
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem GlobalTheory.GlobalModel.exists_map_to_base {U U'' U₀ : Scheme.{0}} {F F'' F₀ O O'' O₀ R V : Type} [Field F] [Field F''] [Field F₀]
    [CommRing O] [CommRing O''] [CommRing O₀] [CommRing R] [CommRing V]
    {c : U ⟶ Sp F} {c'' : U'' ⟶ Sp F''} {c₀ : U₀ ⟶ Sp F₀} {t : SAB H U} {t'' : SAB H U''} {t₀ : SAB H U₀}
    {β : O →+* F} {β'' : O'' →+* F''} {β₀ : O₀ →+* F₀} {ω : R →+* F}
    {C' : Cpt c t β} {C'' : Cpt c'' t'' β''} {C₀ : Cpt c₀ t₀ β₀} {C₁ : Cpt c t ω}
    {b'' : O →+* O''} {r'' : U'' ⟶ U} {ν'' : SABMap t'' t r''} (A'' : C''.Above C' b'' r'' ν'')
    {b₀ : O₀ →+* R} {r : U ⟶ U₀} {ν : SABMap t t₀ r} (A₁ : C₁.Above C₀ b₀ r ν)
    (b₁ : O →+* R) [Mono (spMap b₁)] (hω : ω.comp b₁ = β)
    (f : pullback C'.s (spMap b₁) ⟶ C₁.X) (t₁ : SAB H (pullback C'.s (spMap b₁)))
    (m₁ : SABMap t₁ C'.t (pullback.fst _ _)) (m₂ : SABMap t₁ C₁.t f)
    (h₁ : ∀ g : U ⟶ pullback C'.s (spMap b₁), g ≫ pullback.fst _ _ = C'.j → g ≫ f = C₁.j)
    (h₂ : ∀ y : t.G.left ⟶ t₁.G.left, y ≫ m₁.φ = C'.m.φ → y ≫ m₂.φ = C₁.m.φ)
    (b : O'' →+* V) (e : R →+* V) (he : e.comp b₁ = b.comp b'') :
    ∃ (f' : pullback C''.s (spMap b) ⟶ C₀.X) (τ : SAB H (pullback C''.s (spMap b)))
      (n₁ : SABMap τ C''.t (pullback.fst _ _)) (n₂ : SABMap τ C₀.t f'),
      (∀ g : U'' ⟶ pullback C''.s (spMap b), g ≫ pullback.fst _ _ = C''.j → g ≫ f' = (r'' ≫ r) ≫ C₀.j) ∧
      ∀ y : t''.G.left ⟶ τ.G.left, y ≫ n₁.φ = C''.m.φ → y ≫ n₂.φ = (ν''.φ ≫ ν.φ) ≫ C₀.m.φ := by sorry
