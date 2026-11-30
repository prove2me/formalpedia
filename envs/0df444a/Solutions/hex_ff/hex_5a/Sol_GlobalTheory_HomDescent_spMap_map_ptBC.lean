-- Prove2me | solution 1 for GlobalTheory.HomDescent.spMap_map_ptBC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:19:41.883344+00:00
-- url     : https://prove2.me/submissions/3657408b-5577-4f1e-9724-3702726dded9

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_72.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLinearOfIsMonHom
import Definitions.hex_0f.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SpecialisationNumberFieldAndCountableValues
import Definitions.hex_bf.hex_01.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MorphismsSpreadOutToFgSubalgebra
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_be.hex_97.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PolCountableAndTangentExt
import Theorems.hex_b2.hex_35.Thm_GlobalTheory_HomDescent_spMap_ptBC_eq
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk



set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.HomDescent
open GlobalTheory.Spread
variable {k : Type} [CommRing k] {R S : Type} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
variable {B : Type} [CommRing B] [Algebra k B] {X : Scheme.{0}} (p : X ⟶ Sp k)
namespace GlobalTheory.HomDescent
theorem _root_.solution {t : Sp B ⟶ X} (ht : t ≫ p = spMap (algebraMap k B)) (ρ : R →ₐ[k] S) :
    spMap (Algebra.TensorProduct.map ρ (AlgHom.id k B)).toRingHom ≫ ptBC p t ht R =
      ptBC p t ht S ≫ bcMap p ρ := by
  apply spMap_ptBC_eq
  · rw [Category.assoc, bcMap_fst, ptBC, pullback.lift_fst]
    congr 2
    ext b; simp
  · rw [Category.assoc, bcMap_snd, ptBC, pullback.lift_snd_assoc, spMap_comp]
    congr 1
end GlobalTheory.HomDescent
