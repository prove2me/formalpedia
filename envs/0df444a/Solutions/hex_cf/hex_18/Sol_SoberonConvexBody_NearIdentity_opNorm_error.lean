-- Prove2me | solution 1 for SoberonConvexBody.NearIdentity.opNorm_error
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:53:48.646138+00:00
-- url     : https://prove2.me/submissions/add3bb84-9e72-4a76-976b-a620491f7412

import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_c0.hex_80.Def_SoberonConvexBody_NearIdentity

set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open scoped BigOperators
open Tensors
open SoberonConvexBody.NearIdentity
namespace SoberonConvexBody.NearIdentity
theorem _root_.solution (e : E4 ≃ₗ[Real] E4) (k : Real) (hk0 : 0 ≤ k)
    (he : forall x, norm (e x-x) ≤ k*norm x) :
    norm (e.toContinuousLinearEquiv.toContinuousLinearMap -
      ContinuousLinearMap.id Real E4) ≤ k := by
  apply ContinuousLinearMap.opNorm_le_bound _ hk0
  intro x
  exact he x
end SoberonConvexBody.NearIdentity
