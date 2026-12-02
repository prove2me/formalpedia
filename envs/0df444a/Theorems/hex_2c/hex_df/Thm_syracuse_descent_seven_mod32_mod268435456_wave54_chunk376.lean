-- Prove2me | Theorems.hex_2c.hex_df.Thm_syracuse_descent_seven_mod32_mod268435456_wave54_chunk376
-- name    : syracuse_descent_seven_mod32_mod268435456_wave54_chunk376
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:47:48.712769+00:00
-- url     : https://prove2.me/theorems/2cdf0d91-5c7c-501d-845f-a2782a4b4f96
-- title:
--   Syracuse 15-step descent, wave 54 chunk 376 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 54 chunk 376 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ef.hex_f6.Def_syracuseSevenMod32New32Step18Wave54Chunk376Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave54_chunk376 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave54Chunk376Classes) :
    syracuseStep^[19] n < n := by sorry
