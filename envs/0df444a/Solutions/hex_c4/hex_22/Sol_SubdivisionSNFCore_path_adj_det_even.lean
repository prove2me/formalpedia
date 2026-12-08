-- Prove2me | solution 1 for SubdivisionSNFCore.path_adj_det_even
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T05:10:15.59056+00:00
-- url     : https://prove2.me/submissions/c1dc82b6-3c34-4206-aa96-1baf7cfcf1ae

import Definitions.hex_81.hex_e9.Def_SubdivisionSNFCore_8459FE

open SubdivisionSNFCore

theorem solution (t : Nat) :
    pathAdjDet (2 * t) = (-1 : Int) ^ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hstep : 2 * (t + 1) = 2 * t + 2 := by omega
    rw [hstep, pathAdjDet, ih, Int.pow_succ]
    omega
