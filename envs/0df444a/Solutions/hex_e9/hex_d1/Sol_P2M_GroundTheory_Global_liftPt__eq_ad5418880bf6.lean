-- Prove2me | solution 1 for P2M_GroundTheory_Global_liftPt__eq_ad5418880bf6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:21:18.144137+00:00
-- url     : https://prove2.me/submissions/07411d9b-fb1f-490f-a0b2-d01690a97b8c

import Mathlib
import Definitions.hex_08.hex_cc.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionEval
import Definitions.hex_d2.hex_9d.Def_GroundTheory_GlobalFields_ComplexMultiplication_RespectsAddUniversal
import Definitions.hex_9d.hex_27.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChange
import Definitions.hex_ff.hex_a9.Def_GroundTheory_GlobalFields_ComplexMultiplication_ReductionRespectsAdd
import Theorems.hex_75.hex_4d.Thm_GroundTheory_Global_exists_some_eq
import Theorems.hex_9a.hex_cf.Thm_GroundTheory_Global_algebraMap_gaussX
import Theorems.hex_bb.hex_3b.Thm_GroundTheory_Global_algebraMap_gaussY


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
noncomputable section
open IsLocalRing Polynomial WeierstrassCurve.Affine GroundTheory.Arith.Abelian
open scoped Polynomial.Bivariate
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (W : WeierstrassCurve 𝒪)
variable [DecidableEq (ResidueField (gaussRing (gaussCurve W W)))]
variable [W.IsElliptic]
namespace GroundTheory.Global
theorem _root_.solution : ∃ h, liftPt₁ K W = Point.some
    (algebraMap (gaussRing (gaussCurve W W)) (liftField K W)
      (algebraMap (gaussRing W) _ (gaussX W)))
    (algebraMap (gaussRing (gaussCurve W W)) (liftField K W)
      (algebraMap (gaussRing W) _ (gaussY W))) h := by
  have hx : algebraMap (gaussRing (gaussCurve W W)) (liftField K W)
      (algebraMap (gaussRing W) _ (gaussX W)) =
        algebraMap (W.baseChange K).toAffine.FunctionField _ (genX (W.baseChange K)) := by
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply (gaussRing W)
      (W.baseChange K).toAffine.FunctionField (liftField K W), algebraMap_gaussX]
  have hy : algebraMap (gaussRing (gaussCurve W W)) (liftField K W)
      (algebraMap (gaussRing W) _ (gaussY W)) =
        algebraMap (W.baseChange K).toAffine.FunctionField _ (genY (W.baseChange K)) := by
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply (gaussRing W)
      (W.baseChange K).toAffine.FunctionField (liftField K W), algebraMap_gaussY]
  rw [liftPt₁, GroundTheory.Arith.Abelian.genericPoint, Point.map_some]
  exact exists_some_eq _ hx.symm hy.symm
end GroundTheory.Global
