-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff16.real_three_w000_s000_003
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:58:29.570253+00:00
-- url     : https://prove2.me/submissions/2aab6f70-bcf1-4aa7-b666-fa3b48778091

import Theorems.hex_f1.hex_a3.Thm_HlawkaSchatten_DiagonalCutoff4_cutoff_310
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

theorem _root_.solution :
    ∀ p : ℝ, (16 : ℝ) ≤ p → p ≤ (2049/128 : ℝ) →
      HasHlawkaConstant (lpNorm p : (Fin 3 → ℝ) → ℝ) (cyclicConstant p) := by
  intro p hpa hpb
  have hp : (31 / 10 : ℝ) ≤ p := by linarith only [hpa]
  have hc : HasHlawkaConstant (lpNorm p : (Fin 3 → ℂ) → ℝ) (cyclicConstant p) :=
    (HlawkaSchatten.DiagonalCutoff4.cutoff_310 p hp).1 3
  intro x y z
  simpa only [tripleGap, pairGapSum, pairGap, lpNorm, Pi.add_apply, ← Complex.ofReal_add,
    Complex.norm_real] using hc (fun i => (x i : ℂ)) (fun i => (y i : ℂ)) (fun i => (z i : ℂ))

