-- Prove2me | Theorems.hex_3e.hex_e6.Thm_HlawkaSchatten_DiagonalCutoff16_real_three_w010_s024_025
-- name    : HlawkaSchatten.DiagonalCutoff16.real_three_w010_s024_025
-- status  : Proved
-- author  : @shivm
-- created : 2026-10-26T00:37:42.182596+00:00
-- url     : https://prove2.me/theorems/3ee6eecd-e3eb-4e82-a2eb-cd7dd6ab8cbe
-- title:
--   Sharp real three-dimensional Hlawka bound for 1051/64 <= p <= 4205/256
-- statement:
--   For every real exponent $1051/64\le p\le 4205/256$, the sharp cyclic Hlawka constant $K_p$ satisfies
--   $$\|x\|_p+\|y\|_p+\|z\|_p-\|x+y+z\|_p\le K_p\bigl(2\|x\|_p+2\|y\|_p+2\|z\|_p-\|x+y\|_p-\|x+z\|_p-\|y+z\|_p\bigr)$$
--   for all $x,y,z\in\mathbb R^3$. Here $K_p$ is the original cyclicConstant defined in the parent cutoff-16 mission. This complete small interval is separated from the larger interval solely to fit the platform verification time limit. It makes no claim about other exponents.
-- source:
--   Original cutoff-16 extension, 25 October 2026, complete window 10. Extends Sections 3-5 of Yuxuan Xu, A computer-assisted sharp diagonal Hlawka inequality for real exponents p >= 21, https://github.com/Anchen-AI4Math/hlawka-diagonal-certificates/blob/2f1ec21c8ce4e3d9de33f57119f73f8504de0bd3/paper/main.tex . The normalization, contraction, Hessian and averaging arguments reuse attributed Apache-2.0 Prove2Me proofs; the total-norm barrier and the numerical constants for the present exponent range are new. All reused proofs and new finite comparisons are included in the Lean submission. Subinterval 24 through 25, separated to fit the platform 300-second verification limit.

import Definitions.hex_f1.hex_3a.Def_HlawkaSchatten_GapComparison
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_c4.hex_c4.Def_HlawkaSchatten_DiagonalConstruction_Cyclic
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction

theorem HlawkaSchatten.DiagonalCutoff16.real_three_w010_s024_025 :
    ∀ p : ℝ, (1051/64 : ℝ) ≤ p → p ≤ (4205/256 : ℝ) →
      HasHlawkaConstant (lpNorm p : (Fin 3 → ℝ) → ℝ) (cyclicConstant p) := by sorry
