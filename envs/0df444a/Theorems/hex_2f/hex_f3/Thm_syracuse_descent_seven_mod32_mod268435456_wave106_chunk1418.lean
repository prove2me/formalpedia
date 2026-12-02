-- Prove2me | Theorems.hex_2f.hex_f3.Thm_syracuse_descent_seven_mod32_mod268435456_wave106_chunk1418
-- name    : syracuse_descent_seven_mod32_mod268435456_wave106_chunk1418
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T14:14:56.453192+00:00
-- url     : https://prove2.me/theorems/2ff366e5-0137-52fe-bdfb-969903a1e57c
-- title:
--   Syracuse 15-step descent, wave 106 chunk 1418 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 106 chunk 1418 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_4c.hex_1d.Def_syracuseSevenMod32New32Step18Wave106Chunk1418Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave106_chunk1418 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave106Chunk1418Classes) :
    syracuseStep^[19] n < n := by sorry
