-- Prove2me | solution 1 for GlobalTheory.ArcPointDescent.traitData_desc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T20:12:19.505022+00:00
-- url     : https://prove2.me/submissions/819fd619-e3fd-4d41-8dcb-99a95e33081f

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_a6.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigIsoCongr
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_33.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueFactorOfIsAlgClosed
import Definitions.hex_4f.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ValuationExtension
import Definitions.hex_86.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsCompleteDvrFiniteSubalgebra
import Definitions.hex_01.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ModelPointsEqOfSameDegenerationDataStatement
import Definitions.hex_b3.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ArcGenericPointDescendsToPowerSeries
import Theorems.hex_ab.hex_4c.Thm_GlobalTheory_ArcPointDescent_exists_embedding
import Theorems.hex_29.hex_84.Thm_GlobalTheory_ArcPointDescent_exists_common
import Theorems.hex_5e.hex_91.Thm_GlobalTheory_ArcPointDescent_epi_spMap
import Theorems.hex_d4.hex_aa.Thm_GlobalTheory_ArcPointDescent_sp_comp
import Theorems.hex_ad.hex_4f.Thm_GlobalTheory_ArcPointDescent_sp_sq
import Theorems.hex_34.hex_43.Thm_GlobalTheory_ArcPointDescent_exists_frac
import Theorems.hex_d3.hex_b0.Thm_GlobalTheory_ArcPointDescent_frac_ext
import Theorems.hex_00.hex_1c.Thm_GlobalTheory_ArcPointDescent_exists_closure
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_1f.hex_25.Thm_GlobalTheory_RigidGeneric_Pulls_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_c8.hex_43.Thm_GlobalTheory_ThetaDescent_epi_spMap
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.LN
open GlobalTheory GlobalTheory.ArcPointDescent
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} {Xo : Moduli D l}
  {c : Coeff l}
variable {O' : Type} [CommRing O'] [IsDomain O'] {R₁ : Type} [CommRing R₁] [IsDomain R₁] {g : PowerSeries O' →+* R₁}
  {y₁ : Sp (FractionRing R₁) ⟶ Xo.XF c}
namespace GlobalTheory.ArcPointDescent
theorem _root_.solution {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β} {b : O →+* O'} {a : ArcIn D l β O' b}
    (gam : FractionRing (PowerSeries O') →+* FractionRing R₁)
    (hgam : ∀ r, gam (algebraMap (PowerSeries O') _ r) = algebraMap R₁ _ (g r)) (hg : g.Finite) (h : TraitData Y a g y₁)
    (y : Sp (FractionRing (PowerSeries O')) ⟶ Xo.XF c) (hy : spMap gam ≫ y = y₁) : TraitData Y a (RingHom.id _) y := by
  have gi : Function.Injective g := fun x x' e => IsFractionRing.injective (PowerSeries O') (FractionRing (PowerSeries O'))
    (gam.injective (by rw [hgam, hgam, e]))
  refine ⟨?_, fun V _ _ _ hV φ gV hgV χ hχ => ?_⟩
  · have := epi_spMap gam
    rw [← cancel_epi (spMap gam), ← Category.assoc, hy, h.1, ← Category.assoc, ← Category.assoc (spMap gam),
      ← Category.assoc (spMap gam ≫ _), sp_comp (f := algebraMap (PowerSeries O') (FractionRing (PowerSeries O'))) (g := gam)
        (h := (algebraMap R₁ _).comp g) hgam,
      sp_comp (f := RingHom.id _) (h := (algebraMap R₁ (FractionRing R₁)).comp g) fun _ => rfl,
      sp_comp (f := g) (h := (algebraMap R₁ (FractionRing R₁)).comp g) fun _ => rfl]
  have φi : Function.Injective φ := fun x x' e => IsFractionRing.injective (PowerSeries O') (FractionRing (PowerSeries O'))
    (gV.injective (by rw [hgV, hgV, e]))
  obtain ⟨F, _, _, _, _, _⟩ := exists_closure V
  have Fi := FaithfulSMul.algebraMap_injective V F
  obtain ⟨ψ, ψi, hψ⟩ := exists_embedding g gi hg ((algebraMap V F).comp φ) (Fi.comp φi)
  obtain ⟨W, _, _, _, α, ω, ρ, -, hW, αf, ωi, hα, hρ, -⟩ := exists_common hV g hg φ ψ hψ g hg φ ψ hψ
  have αi : Function.Injective α := fun x x' e => Fi (by rw [← hα, ← hα, e])
  have ρi : Function.Injective ρ := fun x x' e => ψi (by rw [← hρ, ← hρ, e])
  have hc : ∀ r, ρ (g r) = α (φ r) := fun r => ωi (by rw [hρ, hα, hψ]; rfl)
  have αl : IsLocalHom α := αf.to_isIntegral.isLocalHom αi
  obtain ⟨gW, hgW⟩ := exists_frac ((algebraMap W (FractionRing W)).comp ρ) ((IsFractionRing.injective W _).comp ρi)
  obtain ⟨αK, hαK⟩ := exists_frac ((algebraMap W (FractionRing W)).comp α) ((IsFractionRing.injective W _).comp αi)
  have e : gW.comp gam = αK.comp gV := frac_ext fun r => by
    rw [RingHom.comp_apply, RingHom.comp_apply, hgam, hgV, hgW, hαK, RingHom.comp_apply, RingHom.comp_apply, hc]
  obtain ⟨k₁, k₂⟩ := h.2 W hW ρ gW hgW (spMap α ≫ χ) (by
    rw [← hy, Category.assoc, ← Category.assoc, sp_sq (RingHom.congr_fun e), Category.assoc, hχ, ← Category.assoc,
      ← Category.assoc, sp_sq (f := algebraMap V (FractionRing V)) (g := αK) (f' := α)
        (g' := algebraMap W (FractionRing W)) hαK])
  rw [hc] at k₁ k₂
  refine ⟨fun hu => ?_, fun hu => ?_⟩
  · rintro _ ⟨x, rfl⟩
    obtain ⟨x', rfl⟩ := αf.to_isIntegral.comap_surjective αi x
    exact k₁ (hu.map α) ⟨x', rfl⟩
  · obtain ⟨W', _, _, _, io, hW', ioi, iof, hd⟩ := k₂ fun hu' => hu (isUnit_of_map_unit α _ hu')
    refine ⟨W', inferInstance, inferInstance, inferInstance, io.comp α, hW', ioi.comp αi, iof.comp αf, ?_⟩
    have e₁ : io.comp (ρ.comp (g.comp PowerSeries.C)) =
        (io.comp α).comp (φ.comp ((RingHom.id _).comp PowerSeries.C)) := RingHom.ext fun x => congrArg io (hc _)
    rw [e₁, ← Category.assoc, ← spMap_comp] at hd
    exact hd
end GlobalTheory.ArcPointDescent
