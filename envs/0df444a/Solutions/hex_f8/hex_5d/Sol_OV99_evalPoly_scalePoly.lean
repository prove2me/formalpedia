-- Prove2me | solution 1 for OV99.evalPoly_scalePoly
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:55:44.569524+00:00
-- url     : https://prove2.me/submissions/c1891d00-3cc9-40da-90e3-590f190ede10

import Definitions.hex_30.hex_75.Def_OV99MajoranaBlochSICMUBFock_98Y83V
import Theorems.hex_e3.hex_95.Thm_OV99_evalMono_mulMono
import Theorems.hex_2e.hex_7b.Thm_OV99_evalPoly_addTerm

open OV99 OV99.RExpr OV99.GaussInt OV99.Vec3

theorem solution (env : Nat → Int) (c : Int) (m : Mono) (p : Poly) :
    evalPoly env (scalePoly c m p) = (c * evalMono env m) * evalPoly env p := by
  induction p with
  | nil => simp [scalePoly, evalPoly]
  | cons hd rest ih =>
    rcases hd with ⟨c', m'⟩
    simp only [scalePoly, evalPoly, evalPoly_addTerm, evalMono_mulMono, ih, Int.mul_add]
    have hterm : (c * c') * (evalMono env m * evalMono env m') =
        (c * evalMono env m) * (c' * evalMono env m') := by
      rw [Int.mul_assoc c c', ← Int.mul_assoc c' (evalMono env m),
          Int.mul_comm c' (evalMono env m), Int.mul_assoc (evalMono env m) c',
          ← Int.mul_assoc c (evalMono env m)]
    rw [hterm]
