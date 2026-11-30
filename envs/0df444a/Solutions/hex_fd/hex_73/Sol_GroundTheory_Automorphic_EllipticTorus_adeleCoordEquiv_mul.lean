-- Prove2me | solution 1 for GroundTheory.Automorphic.EllipticTorus.adeleCoordEquiv_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:15:07.61344+00:00
-- url     : https://prove2.me/submissions/e1a6dd82-132b-4cb2-811f-febe761f320a

import Mathlib
import Definitions.hex_96.hex_71.Def_CompanionTheory_AutomorphicTheory_UnitriangularMeasure_AdeleCoordinateMeasure_GJGlobalModulus
import Definitions.hex_39.hex_95.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms_BaseChange
import Definitions.hex_9f.hex_00.Def_GroundTheory_GlobalFields_TateThesis_AdeleScaling
import Definitions.hex_6f.hex_39.Def_CompanionTheory_AutomorphicTheory_UnitriangularMeasure_AdeleCoordinateMeasure_EllipticTorusNorm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Automorphic
open NumberField IsDedekindDomain MeasureTheory Measure Matrix GroundTheory.Global
  GroundTheory.Global.AdeleBaseChange GroundTheory.Automorphic.GJMatrix
open scoped NumberField.AdeleRing ENNReal NNReal
noncomputable section
open GroundTheory.Automorphic.EllipticTorus
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
namespace GroundTheory.Automorphic.EllipticTorus
theorem _root_.solution (x : (𝔸[L])ˣ) (y : 𝔸[L]) :
    adeleCoordEquiv K L ((x : 𝔸[L]) * y) =
      adeleCoordEquiv K L y ᵥ* (mulMatrixGL (K := K) x : Matrix _ _ 𝔸[K]) := by
  change _ = _ ᵥ* (Algebra.leftMulMatrix (adeleBasis (Module.finBasis K L)) (x : 𝔸[L]))ᵀ
  rw [Matrix.vecMul_transpose, adeleCoordEquiv, Module.Basis.equivFun_apply, Module.Basis.equivFun_apply,
    Algebra.leftMulMatrix_mulVec_repr]
end GroundTheory.Automorphic.EllipticTorus
