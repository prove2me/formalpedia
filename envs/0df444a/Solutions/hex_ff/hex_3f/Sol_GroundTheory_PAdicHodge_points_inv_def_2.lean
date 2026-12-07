-- Prove2me | solution 2 for GroundTheory.PAdicHodge.points_inv_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:40:32.869662+00:00
-- url     : https://prove2.me/submissions/a0be6095-fb57-4ef1-bdec-977497873f1e

import Mathlib
import Definitions.hex_ba.hex_7b.Def_GroundTheory_PAdicHodge_FiniteFlat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.PAdicHodge
noncomputable section
open Coalgebra Bialgebra HopfAlgebra WithConv CategoryTheory Algebra.TensorProduct
universe u v w w'
variable {R H A : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] [CommRing A] [Algebra R A]
theorem solution (f : WithConv (H →ₐ[R] A)) :
    f⁻¹ = toConv (f.ofConv.comp (HopfAlgebra.antipodeAlgHom R H)) := by 
  rfl
