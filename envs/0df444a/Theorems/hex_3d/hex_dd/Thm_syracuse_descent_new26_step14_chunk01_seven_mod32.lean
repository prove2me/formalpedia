-- Prove2me | Theorems.hex_3d.hex_dd.Thm_syracuse_descent_new26_step14_chunk01_seven_mod32
-- name    : syracuse_descent_new26_step14_chunk01_seven_mod32
-- status  : Proved
-- author  : @Sneed
-- created : 2026-10-01T11:41:49.161684+00:00
-- url     : https://prove2.me/theorems/3ddd4f28-3102-41d8-84e0-61723944b20d
-- title:
--   Syracuse step-14 descent on chunk 1/5 at $2^{26}$
-- statement:
--   For any natural number whose residue modulo $2^{26}$ belongs to the named 678-element chunk, the accelerated Syracuse iterate $T^{14}(n)$ is strictly smaller than $n$. Every representative in this chunk has total stripped exponent $S=25$, with $S+1\le 26$ and $3^{14}<2^{25}$, so the fixed representative certificate transfers to the full residue class.
-- source:
--   Computational certificate child of the Prove2Me Collatz residual tree; uniformity theorem https://prove2.me/theorems/cd79de19-4613-42b0-afc9-48de75023e4a.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_b2.hex_08.Def_syracuseSevenMod32New26Step14Chunk01Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_new26_step14_chunk01_seven_mod32 (n : ℕ)
    (h : n % 67108864 ∈ syracuseSevenMod32New26Step14Chunk01Classes) :
    syracuseStep^[14] n < n := by sorry
