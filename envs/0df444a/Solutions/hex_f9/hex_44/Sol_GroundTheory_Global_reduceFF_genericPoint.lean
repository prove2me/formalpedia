-- Prove2me | solution 1 for GroundTheory.Global.reduceFF_genericPoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T13:09:15.413491+00:00
-- url     : https://prove2.me/submissions/a3f38cd6-dcb9-49d8-bbaa-bce88ec78066

import Mathlib
import Definitions.hex_b0.hex_29.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionIsogeny
import Definitions.hex_cd.hex_e5.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionComp
import Theorems.hex_86.hex_13.Thm_GroundTheory_Arith_Abelian_pointCongr_some
import Theorems.hex_8d.hex_f8.Thm_GroundTheory_Arith_Abelian_xOf_neg
import Theorems.hex_d2.hex_84.Thm_GroundTheory_Arith_Abelian_xOf_some
import Theorems.hex_20.hex_85.Thm_GroundTheory_FunctionField_Place_ordHom_apply
import Theorems.hex_9a.hex_cf.Thm_GroundTheory_Global_algebraMap_gaussX
import Theorems.hex_bb.hex_3b.Thm_GroundTheory_Global_algebraMap_gaussY
import Theorems.hex_75.hex_4d.Thm_GroundTheory_Global_exists_some_eq
import Theorems.hex_a8.hex_8e.Thm_GroundTheory_Global_gaussResidue_gaussX
import Theorems.hex_fe.hex_72.Thm_GroundTheory_Global_gaussResidue_gaussY
import Theorems.hex_40.hex_d8.Thm_GroundTheory_Global_pointMapRing_some
import Theorems.hex_77.hex_49.Thm_GroundTheory_Global_reductionHom_apply
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.Abelian.xOf_neg
attribute [local simp] GroundTheory.Arith.Abelian.xOf_some
attribute [local simp] GroundTheory.FunctionField.Place.ordHom_apply
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom



set_option autoImplicit false
open GroundTheory GroundTheory.Global
noncomputable section
open IsLocalRing Polynomial WeierstrassCurve.Affine GroundTheory.Arith.Abelian
open scoped Polynomial.Bivariate
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (W : WeierstrassCurve 𝒪)
variable [W.IsElliptic]
namespace GroundTheory.Global
theorem _root_.solution :
    reduceFF K W W (GroundTheory.Arith.Abelian.genericPoint (W.baseChange K)) =
      GroundTheory.Arith.Abelian.genericPoint (W.map (residue 𝒪)) := by
  haveI : DecidableEq (ResidueField (gaussRing W)) := Classical.decEq _
  have hx := algebraMap_gaussX W K
  have hy := algebraMap_gaussY W K
  obtain ⟨h₁, e₁⟩ : ∃ h₁ : (curveK (W.baseChange K).toAffine.FunctionField
      (gaussCurve W W)).Nonsingular (algebraMap (gaussRing W) _ (gaussX W))
        (algebraMap (gaussRing W) _ (gaussY W)),
      pointCongr (gaussCurve_map_functionField K W W).symm
        (GroundTheory.Arith.Abelian.genericPoint (W.baseChange K)) = Point.some _ _ h₁ := by
    rw [GroundTheory.Arith.Abelian.genericPoint, pointCongr_some]
    exact exists_some_eq _ hx.symm hy.symm
  have n₁ := nonsingular_residue_of_isElliptic (W.baseChange K).toAffine.FunctionField
    (gaussCurve W W) h₁.1
  obtain ⟨h₂, e₂⟩ := pointMapRing_some (gaussResidue W) ((gaussCurve W W).map (residue _)) n₁
  simp only [reduceFF, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, reductionHom_apply]
  rw [e₁, reducePoint_some_integral _ _ h₁ n₁]
  erw [e₂]
  rw [pointCongr_some, GroundTheory.Arith.Abelian.genericPoint, Point.some.injEq, gaussResidue_gaussX,
    gaussResidue_gaussY]
  exact ⟨rfl, rfl⟩
end GroundTheory.Global
