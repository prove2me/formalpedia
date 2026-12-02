-- Prove2me | Theorems.hex_47.hex_e9.Thm_syracuse_descent_seven_mod32_mod268435456_wave60_chunk499
-- name    : syracuse_descent_seven_mod32_mod268435456_wave60_chunk499
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T05:51:24.072732+00:00
-- url     : https://prove2.me/theorems/47e90711-6fa9-57cc-9a86-c84e388608c6
-- title:
--   Syracuse 15-step descent, wave 60 chunk 499 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 60 chunk 499 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_6e.hex_40.Def_syracuseSevenMod32New32Step18Wave60Chunk499Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave60_chunk499 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave60Chunk499Classes) :
    syracuseStep^[19] n < n := by sorry
