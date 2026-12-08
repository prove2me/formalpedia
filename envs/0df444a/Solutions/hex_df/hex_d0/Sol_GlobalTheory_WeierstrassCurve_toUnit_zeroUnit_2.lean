-- Prove2me | solution 2 for GlobalTheory.WeierstrassCurve.toUnit_zeroUnit
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:43:04.124046+00:00
-- url     : https://prove2.me/submissions/4f11ddd6-f4c2-4718-ba4f-c9103afade7b

import Mathlib
import Definitions.hex_a7.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsStandardSmoothOfRelativeDimensionAwayJacobian
import Definitions.hex_30.hex_45.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_MulLeftCompOfPullbackPointEquivMul
import Definitions.hex_70.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IrrelevantLeMapLinearGradedMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open HomogeneousIdeal
universe u
noncomputable section
open GlobalTheory
open GlobalTheory.WeierstrassCurve
attribute [local instance] MvPolynomial.gradedAlgebra
variable {R : Type u} [CommRing R] (W : WeierstrassCurve R)
variable {A : Type*} [CommRing A]
theorem solution (A : Type u) [CommRing A] [Algebra R A] :
    toUnit (specOver R A) ≫ zeroUnit W = zeroOver W A := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
