-- Prove2me | solution 1 for MMSAuditStability.evalP_scale
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:24:44.914824+00:00
-- url     : https://prove2.me/submissions/56047e0e-369e-4aa2-9288-65eb56694611

import Definitions.hex_f2.hex_81.Def_MMSAuditStabilitySharp_99VAFE

open MMSAuditStability

theorem solution (x c : Int) (p : List Int) :
    evalP x (polyScale c p) = c * evalP x p := by
  induction p with
  | nil => change 0 = c * 0; exact (Int.mul_zero c).symm
  | cons a as ih =>
    change c * a + x * evalP x (polyScale c as) = c * (a + x * evalP x as)
    rw [ih, Int.mul_add, Int.mul_left_comm x c (evalP x as)]
