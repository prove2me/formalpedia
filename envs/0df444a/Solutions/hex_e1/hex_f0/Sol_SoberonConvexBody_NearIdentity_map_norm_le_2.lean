-- Prove2me | solution 2 for SoberonConvexBody.NearIdentity.map_norm_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:14:18.047728+00:00
-- url     : https://prove2.me/submissions/8eef3e63-5a3a-4fba-aca1-d0d7cdfce6a4

import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_c0.hex_80.Def_SoberonConvexBody_NearIdentity

set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open scoped BigOperators
open Tensors
open SoberonConvexBody.NearIdentity
namespace SoberonConvexBody.NearIdentity
theorem _root_.solution (A : E4 →ₗ[Real] E4) (k : Real)
    (hA : forall x, norm (A x-x) ≤ k*norm x) (x : E4) :
    norm (A x) ≤ (1+k)*norm x := by
  have h : A x = (A x - x) + x := by abel
  rw [h]
  have ht := norm_add_le (A x - x) x
  nlinarith [hA x]
end SoberonConvexBody.NearIdentity
