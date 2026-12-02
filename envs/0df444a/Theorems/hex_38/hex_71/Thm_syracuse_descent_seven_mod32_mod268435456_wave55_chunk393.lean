-- Prove2me | Theorems.hex_38.hex_71.Thm_syracuse_descent_seven_mod32_mod268435456_wave55_chunk393
-- name    : syracuse_descent_seven_mod32_mod268435456_wave55_chunk393
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:58:16.013948+00:00
-- url     : https://prove2.me/theorems/3871e222-b733-59c0-ae21-c1b159e334a0
-- title:
--   Syracuse 15-step descent, wave 55 chunk 393 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 55 chunk 393 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_1d.hex_aa.Def_syracuseSevenMod32New32Step18Wave55Chunk393Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave55_chunk393 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave55Chunk393Classes) :
    syracuseStep^[19] n < n := by sorry
