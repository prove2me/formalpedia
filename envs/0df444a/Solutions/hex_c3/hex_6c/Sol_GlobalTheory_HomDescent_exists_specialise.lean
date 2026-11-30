-- Prove2me | solution 1 for GlobalTheory.HomDescent.exists_specialise
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T08:56:45.625887+00:00
-- url     : https://prove2.me/submissions/65da2a19-6e2a-473e-87fa-c6cebfc862d7

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_72.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLinearOfIsMonHom
import Definitions.hex_0f.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SpecialisationNumberFieldAndCountableValues
import Definitions.hex_bf.hex_01.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MorphismsSpreadOutToFgSubalgebra
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_be.hex_97.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PolCountableAndTangentExt
import Theorems.hex_19.hex_3f.Thm_GlobalTheory_HomDescent_exists_isMonHom_pull
import Theorems.hex_0f.hex_4a.Thm_GlobalTheory_HomDescent_isGrpPullback_bcMap
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.HomDescent
open GlobalTheory.Spread
variable {k : Type} [CommRing k] {R S : Type} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
namespace GlobalTheory.HomDescent
theorem _root_.solution {A A' : Over (Sp k)} [GrpObj A] [GrpObj A']
    (f : (Over.pullback (spMap (algebraMap k R))).obj A ⟶ (Over.pullback (spMap (algebraMap k R))).obj A')
    [IsMonHom f] (ρ : R →ₐ[k] S) :
    ∃ g : (Over.pullback (spMap (algebraMap k S))).obj A ⟶ (Over.pullback (spMap (algebraMap k S))).obj A',
      IsMonHom g ∧ g.left ≫ pullback.fst _ _ = bcMap A.hom ρ ≫ f.left ≫ pullback.fst _ _ := by
  obtain ⟨g, hg, e⟩ := exists_isMonHom_pull (isGrpPullback_bcMap A ρ) (isGrpPullback_bcMap A' ρ) f
  refine ⟨g, hg, ?_⟩
  rw [← Category.assoc, ← e, Category.assoc]
  exact congrArg (g.left ≫ ·) (bcMap_fst A'.hom ρ).symm
end GlobalTheory.HomDescent
