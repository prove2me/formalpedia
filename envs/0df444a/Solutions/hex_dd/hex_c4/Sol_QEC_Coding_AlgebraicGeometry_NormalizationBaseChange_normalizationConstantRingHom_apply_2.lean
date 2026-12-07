-- Prove2me | solution 2 for QEC.Coding.AlgebraicGeometry.NormalizationBaseChange.normalizationConstantRingHom_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:46:34.807482+00:00
-- url     : https://prove2.me/submissions/abcf9440-200b-4a65-808a-be34e64e517f

import Mathlib.AlgebraicGeometry.Pullbacks
import Definitions.hex_3d.hex_28.Def_QEC_Coding_AlgebraicGeometry_Schemes_NormalizationBaseChange
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.AlgebraicGeometry QEC.Coding.AlgebraicGeometry.NormalizationBaseChange
variable {R A B : Type*} [CommSemiring R] [Semiring A] [Semiring B]
  [Algebra R A] [Algebra R B]
open scoped TensorProduct
variable {R₀ S₀ A₀ D₀ : Type} [CommRing R₀] [CommRing S₀] [CommRing A₀] [CommRing D₀]
  [Algebra R₀ S₀] [Algebra R₀ A₀]
theorem solution (e : S₀ ⊗[R₀] A₀ →+* D₀) (c : S₀) :
    normalizationConstantRingHom e c = e (c ⊗ₜ[R₀] (1 : A₀)) := by 
  rfl
