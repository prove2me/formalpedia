-- Prove2me | solution 1 for GlobalTheory.SS.ArcInf.TwoVar.rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T09:09:19.350299+00:00
-- url     : https://prove2.me/submissions/93a9bad6-a907-47f1-80b6-f98a926e0272

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_b2.hex_b7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LawsChart
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_26.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PlOrdSomeOfAssociated
import Definitions.hex_44.hex_76.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_SemistableFin
import Definitions.hex_16.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_AlgOverHomSurjective
import Definitions.hex_73.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAffineUnitChartSmoothGroupSchemeStatement
import Definitions.hex_3d.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBasicOpenFactorFieldPointAffineOpenStatement
import Definitions.hex_00.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsArcQuotientTwoVariableCoordsStatement
import Definitions.hex_3c.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SubstTwoVariablesIdentitiesStatement
import Definitions.hex_90.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLeadingQuotientWeightedArcsStatement
import Definitions.hex_c2.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_InfinitePowCharEqOneOfAdditiveFamilyStatement
import Definitions.hex_2a.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsOneParameterSubgroupOfRationalFamilyStatement
import Definitions.hex_e4.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ArcExtendsOfRegularSecondAxisStatement
import Definitions.hex_4c.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PowerSeriesGenericRelationChainStatement
import Definitions.hex_02.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_WeightedOrderSlopeComparisonStatement
import Definitions.hex_ad.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_InfiniteTorsionOrCocharacterOfArcAtInfinity
import Theorems.hex_3c.hex_1f.Thm_GlobalTheory_SS_ArcInf_laurentCoeffEvalLinear_apply
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_be.hex_e4.Thm_GlobalTheory_SS_ArcInf_TwoVar_arc
import Theorems.hex_e9.hex_f8.Thm_GlobalTheory_SS_ArcInf_algOverHom_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.SS
noncomputable section
open GlobalTheory GlobalTheory.SS GlobalTheory.SS.ArcInf
variable {k : Type} [Field k]
variable {G : Over (Sp k)} [GrpObj G] (a : algOver k (FractionRing (PowerSeries k)) ⟶ G)
variable {a}
variable {A : Type} [CommRing A] [Algebra k A] {j : algOver k A ⟶ G} {ε : A →ₐ[k] k} {r : ℕ} {f : Fin r → A}
  {h : Fin r → MvPowerSeries (Fin 2) k} {d : MvPowerSeries (Fin 2) k}
namespace GlobalTheory.SS.ArcInf
namespace TwoVar
theorem _root_.solution (hc : IsChart G j ε f) (ht : TwoVar j f a h d) {z w : PowerSeries k}
    (hz : PowerSeries.constantCoeff z = 0)
    (hw : PowerSeries.constantCoeff w = 0) (hz0 : z ≠ 0) (hw0 : w ≠ 0)
    (hd : MvPowerSeries.subst (![z, w] : Fin 2 → PowerSeries k) d ≠ 0) (y : Fin r → PowerSeries k)
    (hy : ∀ i, y i * MvPowerSeries.subst (![z, w] : Fin 2 → PowerSeries k) d =
      MvPowerSeries.subst (![z, w] : Fin 2 → PowerSeries k) (h i)) :
    ∃ χ : A →ₐ[k] k, (∀ i, χ (f i) = PowerSeries.constantCoeff (y i)) ∧ Rel a z w (algOverHom χ ≫ j) := by
  obtain ⟨χ, h1, h2⟩ := ht.arc hz hw hz0 hw0 hd
  have hf : ∀ i, χ (f i) = toK k (y i) := fun i => by
    have := h1 i
    rw [← hy i, map_mul] at this
    exact mul_right_cancel₀ (fun e => hd (toK_injective (e.trans (map_zero _).symm))) this
  have hm : ∀ x, χ x ∈ (toK k).range := fun x => by
    have : Algebra.adjoin k (Set.range f) ≤ (toK k).range.comap χ :=
      Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact ⟨y i, (hf i).symm⟩)
    exact this (hc.2.2.1 ▸ Algebra.mem_top)
  let χ₀ : A →ₐ[k] PowerSeries k :=
    (AlgEquiv.ofInjective (toK k) toK_injective).symm.toAlgHom.comp (χ.codRestrict _ hm)
  have e : (toK k).comp χ₀ = χ := by
    ext x
    exact congrArg Subtype.val ((AlgEquiv.ofInjective (toK k) toK_injective).apply_symm_apply ⟨χ x, hm x⟩)
  refine ⟨(ev0 k).comp χ₀, fun i => ?_, algOverHom χ₀ ≫ j, ?_, ?_⟩
  · have : χ₀ (f i) = y i := toK_injective ((AlgHom.congr_fun e (f i)).trans (hf i))
    rw [AlgHom.comp_apply, this, laurentCoeffEvalLinear_apply]
  · rw [h2, ← Category.assoc, ← algOverHom_comp, e]
  · rw [← Category.assoc, ← algOverHom_comp]
end TwoVar
end GlobalTheory.SS.ArcInf
