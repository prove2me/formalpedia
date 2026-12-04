-- Prove2me | solution 1 for GroundTheory.Global.reduceFF_some
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T13:11:06.278174+00:00
-- url     : https://prove2.me/submissions/84cda086-2846-4841-becb-8e43900a7746

import Mathlib
import Definitions.hex_b0.hex_29.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionIsogeny
import Definitions.hex_cd.hex_e5.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionComp
import Theorems.hex_86.hex_13.Thm_GroundTheory_Arith_Abelian_pointCongr_some
import Theorems.hex_8d.hex_f8.Thm_GroundTheory_Arith_Abelian_xOf_neg
import Theorems.hex_d2.hex_84.Thm_GroundTheory_Arith_Abelian_xOf_some
import Theorems.hex_20.hex_85.Thm_GroundTheory_FunctionField_Place_ordHom_apply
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
omit [W.IsElliptic]
namespace GroundTheory.Global
theorem _root_.solution (V : WeierstrassCurve 𝒪) [V.IsElliptic] {x y : gaussRing W}
    (h : ((V.baseChange K).baseChange (W.baseChange K).toAffine.FunctionField).toAffine.Nonsingular
      (algebraMap (gaussRing W) _ x) (algebraMap (gaussRing W) _ y)) :
    ∃ h', reduceFF K W V (Point.some _ _ h) =
      Point.some (gaussResidue W (residue _ x)) (gaussResidue W (residue _ y)) h' := by
  haveI : DecidableEq (ResidueField (gaussRing W)) := Classical.decEq _
  have h₁ : (curveK (W.baseChange K).toAffine.FunctionField (gaussCurve W V)).Nonsingular
      (algebraMap (gaussRing W) _ x) (algebraMap (gaussRing W) _ y) := by
    show ((gaussCurve W V).map (algebraMap _ _)).toAffine.Nonsingular _ _
    rw [gaussCurve_map_functionField]; exact h
  have e₁ : pointCongr (gaussCurve_map_functionField K W V).symm (Point.some _ _ h) =
      Point.some _ _ h₁ := pointCongr_some _ h
  have n₁ := nonsingular_residue_of_isElliptic (W.baseChange K).toAffine.FunctionField
    (gaussCurve W V) h₁.1
  obtain ⟨h₂, e₂⟩ := pointMapRing_some (gaussResidue W) ((gaussCurve W V).map (residue _)) n₁
  refine ⟨by rw [← gaussCurve_map_residue W V]; exact h₂, ?_⟩
  simp only [reduceFF, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, reductionHom_apply]
  rw [e₁, reducePoint_some_integral _ _ h₁ n₁]
  erw [e₂]
  rw [pointCongr_some]
end GroundTheory.Global
