-- Prove2me | solution 1 for OV99.evalMono_mulMono
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:54:54.439806+00:00
-- url     : https://prove2.me/submissions/74a7f957-3227-40cc-b98e-423e407df0ac

import Definitions.hex_30.hex_75.Def_OV99MajoranaBlochSICMUBFock_98Y83V
import Theorems.hex_a2.hex_ad.Thm_OV99_evalMono_insertVar

open OV99 OV99.RExpr OV99.GaussInt OV99.Vec3

theorem solution (env : Nat → Int) (m1 m2 : Mono) :
    evalMono env (mulMono m1 m2) = evalMono env m1 * evalMono env m2 := by
  induction m1 with
  | nil => simp [mulMono, evalMono]
  | cons k ks ih =>
    simp only [mulMono, evalMono, evalMono_insertVar, ih, Int.mul_assoc]
