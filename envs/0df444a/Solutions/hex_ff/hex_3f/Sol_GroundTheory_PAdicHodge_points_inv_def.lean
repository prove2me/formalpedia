-- Prove2me | solution 1 for GroundTheory.PAdicHodge.points_inv_def
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:21:44.409638+00:00
-- url     : https://prove2.me/submissions/2898138d-c2f1-4205-85b7-0d918fbf15d9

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
namespace GroundTheory.PAdicHodge
theorem _root_.solution (f : WithConv (H →ₐ[R] A)) :
    f⁻¹ = toConv (f.ofConv.comp (HopfAlgebra.antipodeAlgHom R H)) := rfl
end GroundTheory.PAdicHodge
