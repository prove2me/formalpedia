-- Prove2me | solution 1 for SoberonConvexBody.NearIdentity.map_norm_le
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-29T23:24:33.736316+00:00
-- url     : https://prove2.me/submissions/e9d8a703-8a17-416f-912e-36b8c0a10b66

import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_c0.hex_80.Def_SoberonConvexBody_NearIdentity
import Mathlib.Tactic

set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open scoped BigOperators
open Tensors
open SoberonConvexBody.NearIdentity
theorem _root_.solution (A : E4 →ₗ[Real] E4) (k : Real)
    (hA : forall x, norm (A x-x) ≤ k*norm x) (x : E4) :
    norm (A x) ≤ (1+k)*norm x  := by
  have h : A x = (A x - x) + x := by abel
  calc norm (A x) = norm ((A x - x) + x) := by rw [← h]
    _ ≤ norm (A x - x) + norm x := norm_add_le _ _
    _ ≤ k * norm x + norm x := by linarith [hA x]
    _ = (1+k) * norm x := by ring

