-- Prove2me | Theorems.hex_36.hex_86.Thm_syracuse_descent_seven_mod32_mod268435456_wave43_chunk155
-- name    : syracuse_descent_seven_mod32_mod268435456_wave43_chunk155
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T02:50:33.266155+00:00
-- url     : https://prove2.me/theorems/3686d0c9-fd3d-5ced-af90-3507c0eecc26
-- title:
--   Syracuse 15-step descent, wave 43 chunk 155 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 43 chunk 155 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_d2.hex_9c.Def_syracuseSevenMod32New32Step18Wave43Chunk155Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave43_chunk155 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave43Chunk155Classes) :
    syracuseStep^[19] n < n := by sorry
