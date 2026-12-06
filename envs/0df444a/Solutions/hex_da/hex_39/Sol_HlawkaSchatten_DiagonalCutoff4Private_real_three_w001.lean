-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4Private.real_three_w001
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:58:23.593015+00:00
-- url     : https://prove2.me/submissions/0d5c602a-3e53-4e06-a6db-8b756c9f8b35

import Theorems.hex_f1.hex_a3.Thm_HlawkaSchatten_DiagonalCutoff4_cutoff_310
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

namespace HlawkaSchatten.DiagonalCutoff4Private

theorem _root_.solution (p : ℝ) (hpa : (17/4 : ℝ) ≤ p) (hpb : p ≤ (18/4 : ℝ)) :
    HasHlawkaConstant (lpNorm p : (Fin 3 → ℝ) → ℝ) (cyclicConstant p) := by
  have hp : (31 / 10 : ℝ) ≤ p := by linarith only [hpa]
  have hc : HasHlawkaConstant (lpNorm p : (Fin 3 → ℂ) → ℝ) (cyclicConstant p) :=
    (HlawkaSchatten.DiagonalCutoff4.cutoff_310 p hp).1 3
  intro x y z
  simpa only [tripleGap, pairGapSum, pairGap, lpNorm, Pi.add_apply, ← Complex.ofReal_add,
    Complex.norm_real] using hc (fun i => (x i : ℂ)) (fun i => (y i : ℂ)) (fun i => (z i : ℂ))

end HlawkaSchatten.DiagonalCutoff4Private
