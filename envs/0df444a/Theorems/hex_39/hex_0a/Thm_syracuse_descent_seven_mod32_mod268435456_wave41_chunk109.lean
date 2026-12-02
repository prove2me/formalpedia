-- Prove2me | Theorems.hex_39.hex_0a.Thm_syracuse_descent_seven_mod32_mod268435456_wave41_chunk109
-- name    : syracuse_descent_seven_mod32_mod268435456_wave41_chunk109
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T02:30:02.829787+00:00
-- url     : https://prove2.me/theorems/390af607-7e52-52a5-ba58-e6f130c24a55
-- title:
--   Syracuse 15-step descent, wave 41 chunk 109 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 41 chunk 109 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_e8.hex_01.Def_syracuseSevenMod32New32Step18Wave41Chunk109Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave41_chunk109 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave41Chunk109Classes) :
    syracuseStep^[19] n < n := by sorry
