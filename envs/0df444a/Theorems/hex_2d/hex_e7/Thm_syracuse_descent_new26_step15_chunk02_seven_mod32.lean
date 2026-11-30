-- Prove2me | Theorems.hex_2d.hex_e7.Thm_syracuse_descent_new26_step15_chunk02_seven_mod32
-- name    : syracuse_descent_new26_step15_chunk02_seven_mod32
-- status  : Proved
-- author  : @Sneed
-- created : 2026-10-01T11:41:58.593538+00:00
-- url     : https://prove2.me/theorems/2de7fe0c-95a5-4905-9aef-9205fee89efe
-- title:
--   Syracuse step-15 descent on chunk 2/13 at $2^{26}$
-- statement:
--   For any natural number whose residue modulo $2^{26}$ belongs to the named 746-element chunk, the accelerated Syracuse iterate $T^{15}(n)$ is strictly smaller than $n$. Every representative in this chunk has total stripped exponent $S=25$, with $S+1\le 26$ and $3^{15}<2^{25}$, so the fixed representative certificate transfers to the full residue class.
-- source:
--   Computational certificate child of the Prove2Me Collatz residual tree; uniformity theorem https://prove2.me/theorems/cd79de19-4613-42b0-afc9-48de75023e4a.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_02.hex_40.Def_syracuseSevenMod32New26Step15Chunk02Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_new26_step15_chunk02_seven_mod32 (n : ℕ)
    (h : n % 67108864 ∈ syracuseSevenMod32New26Step15Chunk02Classes) :
    syracuseStep^[15] n < n := by sorry
