-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Approx.exists_fg_smoothOfRelativeDimension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:48:55.214268+00:00
-- url     : https://prove2.me/submissions/f4f87f59-cd93-46a0-b313-56308488eef4

import Mathlib
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_e2.hex_8d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_AbelianSchemeQuotients_IsAbelianScheme
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_97.hex_5b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CubeTheorem_0981a103bc2b86e9
import Definitions.hex_bf.hex_01.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MorphismsSpreadOutToFgSubalgebra
import Definitions.hex_f1.hex_30.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_SmoothMorphisms_ExistsFgSmoothOfRelativeDimension
import Theorems.hex_9f.hex_69.Thm_GlobalTheory_CompanionTheory_Ar_Approx_smoothOfRelativeDimension_snd
import Theorems.hex_4e.hex_d6.Thm_GlobalTheory_CompanionTheory_Ar_Approx_preimage_dimLocus_eq_top

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.MonObj
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Approx
open GlobalTheory.Spread
namespace GlobalTheory.CompanionTheory.Ar.Approx
theorem _root_.solution : ∀ (k V : Type) [CommRing k] [IsNoetherianRing k]
    [CommRing V] [Algebra k V] (X : Scheme.{0}) (p : X ⟶ Sp k) (g : ℕ), Smooth p → QuasiCompact p →
    SmoothOfRelativeDimension g (pullback.snd p (spMap (algebraMap k V))) →
    ∃ R : Subalgebra k V, R.FG ∧ SmoothOfRelativeDimension g (pullback.snd p (spMap (algebraMap k R))) := by
  intro k V _ _ _ _ X p g hs hq h
  classical
  let s : (Finset V)ᵒᵖ := .op ∅
  let π : (bcDiagram p V).obj s ⟶ X := pullback.fst p _
  have hπ : (bcCone p V).π.app s ≫ π = pullback.fst p _ := bcMap_fst _ _
  obtain ⟨j, f, hj⟩ := exists_map_eq_top (bcDiagram p V) (bcCone p V) (isLimitBcCone p V)
    (π ⁻¹ᵁ dimLocus p g) (by
      rw [← Scheme.Hom.comp_preimage, hπ]
      exact preimage_dimLocus_eq_top p _ g h)
  refine ⟨Algebra.adjoin k (j.unop : Set V), Subalgebra.fg_adjoin_finset _,
    smoothOfRelativeDimension_snd p _ g ?_⟩
  have e : (bcDiagram p V).map f ≫ π = pullback.fst p _ := bcMap_fst _ _
  rwa [← Scheme.Hom.comp_preimage, e] at hj
end GlobalTheory.CompanionTheory.Ar.Approx
