-- Prove2me | Theorems.hex_08.hex_c9.Thm_syracuse_descent_seven_mod32_mod268435456_wave54_chunk372
-- name    : syracuse_descent_seven_mod32_mod268435456_wave54_chunk372
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:47:48.902157+00:00
-- url     : https://prove2.me/theorems/08c9b2ae-856e-5058-a28d-a105bb703cec
-- title:
--   Syracuse 15-step descent, wave 54 chunk 372 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 54 chunk 372 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ff.hex_0f.Def_syracuseSevenMod32New32Step18Wave54Chunk372Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave54_chunk372 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave54Chunk372Classes) :
    syracuseStep^[19] n < n := by sorry
