-- Prove2me | Theorems.hex_1e.hex_4a.Thm_syracuse_descent_seven_mod32_mod268435456_wave71_chunk720
-- name    : syracuse_descent_seven_mod32_mod268435456_wave71_chunk720
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T07:49:32.472936+00:00
-- url     : https://prove2.me/theorems/1e4a87cc-c918-54d3-8381-5f44d711c023
-- title:
--   Syracuse 15-step descent, wave 71 chunk 720 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 71 chunk 720 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_bc.hex_e1.Def_syracuseSevenMod32New32Step18Wave71Chunk720Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave71_chunk720 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave71Chunk720Classes) :
    syracuseStep^[19] n < n := by sorry
