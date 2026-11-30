-- Prove2me | solution 1 for SoberonConvexBody.NearIdentity.equivalence_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:10:36.632317+00:00
-- url     : https://prove2.me/submissions/5a2132c0-9fc9-4c11-b672-b4fc65008500

import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_c0.hex_80.Def_SoberonConvexBody_NearIdentity

set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open scoped BigOperators
open Tensors
open SoberonConvexBody.NearIdentity
namespace SoberonConvexBody.NearIdentity
theorem _root_.solution (A : E4 →ₗ[Real] E4) (k : Real) (hk : k < 1)
    (hA : forall x, norm (A x-x) ≤ k*norm x) (x : E4) :
    equivalence A k hk hA x = A x := rfl
end SoberonConvexBody.NearIdentity
