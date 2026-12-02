-- Prove2me | Theorems.hex_36.hex_91.Thm_syracuse_descent_seven_mod32_mod268435456_wave102_chunk1323
-- name    : syracuse_descent_seven_mod32_mod268435456_wave102_chunk1323
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T13:29:14.757531+00:00
-- url     : https://prove2.me/theorems/36917da9-74fd-5b46-9d86-a2c7be2905b4
-- title:
--   Syracuse 15-step descent, wave 102 chunk 1323 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 102 chunk 1323 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_06.hex_9c.Def_syracuseSevenMod32New32Step18Wave102Chunk1323Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave102_chunk1323 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave102Chunk1323Classes) :
    syracuseStep^[19] n < n := by sorry
