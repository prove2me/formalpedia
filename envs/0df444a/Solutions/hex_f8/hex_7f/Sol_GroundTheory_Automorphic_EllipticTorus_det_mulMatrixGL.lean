-- Prove2me | solution 1 for GroundTheory.Automorphic.EllipticTorus.det_mulMatrixGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:15:11.14254+00:00
-- url     : https://prove2.me/submissions/703d39bd-9a40-4f00-8bce-2f69a0f299f7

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
theorem _root_.solution (x : (𝔸[L])ˣ) :
    ((Matrix.GeneralLinearGroup.det (mulMatrixGL (K := K) x) : (𝔸[K])ˣ) : 𝔸[K]) =
      Algebra.norm 𝔸[K] (x : 𝔸[L]) := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, Algebra.norm_eq_matrix_det
    (adeleBasis (Module.finBasis K L))]
  exact Matrix.det_transpose _
end GroundTheory.Automorphic.EllipticTorus
