-- Prove2me | Theorems.hex_0d.hex_9c.Thm_HlawkaTrial_threshold_from_upper
-- name    : HlawkaTrial.threshold_from_upper
-- status  : Proved
-- author  : @scuba8684
-- created : 2026-11-28T09:39:07.108175+00:00
-- url     : https://prove2.me/theorems/0d9cd8be-4608-41f1-9d60-e9a588be8883
-- title:
--   The Hlawka upper-interval premise gives the exact threshold in every finite dimension
-- statement:
--   Set $p_*=\log 3/\log(3/2)$ and write $C(p)$ for the cyclic constant in the real coordinate Hlawka problem. For a size function $N$ write $D_N(x,y)=N(x)+N(y)-N(x+y)$. Assume that for every $p\in[p_*,4]$, the three-coordinate $\ell^p$ norm obeys the Hlawka deficit inequality with constant $C(p)$. Then the $\ell^{p_*}$ norm $N$ in every finite real coordinate dimension satisfies
--
--   $$
--   N(x)+N(y)+N(z)-N(x+y+z)
--   \leq D_N(x,y)+D_N(x,z)+D_N(y,z).
--   $$
--
--   The result transfers the assumed three-coordinate upper inequality to the constant-one endpoint in all finite coordinate dimensions.
-- source:
--   Original Prove2Me paired Hlawka endpoint trial for the stated interval premise, https://prove2.me/theorems/f2e75c6b-eda8-47e1-8d1f-64207f559bc6. Uses the public cyclic bounds and finite-dimension lift with their original attribution.

import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Mathlib.Analysis.SpecialFunctions.Log.Basic
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

theorem HlawkaTrial.threshold_from_upper
    (h : ∀ p : ℝ, (Real.log 3 / Real.log (3 / 2)) ≤ p → p ≤ 4 →
      HasHlawkaConstant (lpNorm p : (Fin 3 → ℝ) → ℝ) (cyclicConstant p)) (n : ℕ) :
    HasHlawkaConstant (lpNorm (Real.log 3 / Real.log (3 / 2)) : (Fin n → ℝ) → ℝ) 1 := by sorry
