-- Prove2me | solution 1 for GlobalTheory.ObjTheta.root_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:10:29.927968+00:00
-- url     : https://prove2.me/submissions/de3e2a7d-5c7d-4ff3-b95b-988bc6d3422a

import Mathlib
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_55.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjIsAbelianSchemeDimRigidifiedSym
import Definitions.hex_41.hex_13.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsEquivStdSymp
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_56.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfMemChart
import Definitions.hex_90.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LocGenOfTrivial
import Definitions.hex_b4.hex_32.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueWeilIs
import Definitions.hex_af.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsCommVOfLe
import Definitions.hex_90.hex_42.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsAlternatingSkewNatural
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_51.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsWeilIsRoot
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
open GlobalTheory GlobalTheory.ObjTheta
namespace GlobalTheory.ObjTheta
theorem _root_.solution {S : Scheme.{0}} {n : ℕ} (hn : IsUnit (n : Γ(S, ⊤))) {u v : Γ(S, ⊤)ˣ} (hu : u ^ n = 1) (hv : v ^ n = 1)
    (h : ∀ (K : Type) [Field K] [IsAlgClosed K] (x : Sp K ⟶ S),
      Units.map x.appTop.hom.toMonoidHom u = Units.map x.appTop.hom.toMonoidHom v) : u = v := by
  let w : Γ(S, ⊤) := (u * v⁻¹ : Γ(S, ⊤)ˣ)
  have hw : w ^ n = 1 := by
    have : (u * v⁻¹) ^ n = 1 := by rw [mul_pow, inv_pow, hu, hv, inv_one, _root_.mul_one]
    exact congrArg Units.val this
  have unit : IsUnit (∑ i ∈ Finset.range n, w ^ i) := by
    refine RingedSpace.isUnit_of_isUnit_germ S.toLocallyRingedSpace.toRingedSpace ⊤ _ fun p hp => ?_
    refine (S.mem_basicOpen _ p hp).1 ?_
    let K := AlgebraicClosure (S.residueField p)
    let x : Sp K ⟶ S := Spec.map (CommRingCat.ofHom (algebraMap (S.residueField p) K)) ≫ S.fromSpecResidueField p
    have hx : x (default : PrimeSpectrum K) = p := Scheme.fromSpecResidueField_apply p _
    have h1 : x.appTop.hom w = 1 := by
      have : Units.map x.appTop.hom.toMonoidHom (u * v⁻¹) = 1 := by
        rw [map_mul, map_inv, h K x, mul_inv_cancel]
      exact congrArg Units.val this
    have h2 : IsUnit (x.appTop.hom (∑ i ∈ Finset.range n, w ^ i)) := by
      rw [map_sum]
      simp only [map_pow, h1, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, _root_.mul_one]
      simpa using hn.map x.appTop.hom
    have h3 : x ⁻¹ᵁ S.basicOpen (∑ i ∈ Finset.range n, w ^ i) = ⊤ := by
      rw [Scheme.preimage_basicOpen_top]
      exact Scheme.basicOpen_of_isUnit _ h2
    rw [← hx]
    exact (h3.ge : _) (Set.mem_univ (default : PrimeSpectrum K))
  have h0 : w - 1 = 0 := by
    have := geom_sum_mul w n
    rw [hw, sub_self] at this
    exact (unit.mul_right_eq_zero).1 this
  exact mul_inv_eq_one.1 (Units.ext (sub_eq_zero.1 h0))
end GlobalTheory.ObjTheta
