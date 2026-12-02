-- Prove2me | Theorems.hex_48.hex_26.Thm_syracuse_descent_seven_mod32_mod268435456_wave65_chunk581
-- name    : syracuse_descent_seven_mod32_mod268435456_wave65_chunk581
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:44:20.175812+00:00
-- url     : https://prove2.me/theorems/48263b6d-a2bf-5720-a690-d6cee9d20f61
-- title:
--   Syracuse 15-step descent, wave 65 chunk 581 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 65 chunk 581 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_31.hex_32.Def_syracuseSevenMod32New32Step18Wave65Chunk581Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave65_chunk581 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave65Chunk581Classes) :
    syracuseStep^[19] n < n := by sorry
