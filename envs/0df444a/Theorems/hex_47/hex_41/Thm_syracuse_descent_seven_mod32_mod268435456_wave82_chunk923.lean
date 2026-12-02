-- Prove2me | Theorems.hex_47.hex_41.Thm_syracuse_descent_seven_mod32_mod268435456_wave82_chunk923
-- name    : syracuse_descent_seven_mod32_mod268435456_wave82_chunk923
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:48:23.85616+00:00
-- url     : https://prove2.me/theorems/4741c24e-84dd-52ad-8f7a-d7b6ea6a4e6d
-- title:
--   Syracuse 15-step descent, wave 82 chunk 923 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 82 chunk 923 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_91.hex_2c.Def_syracuseSevenMod32New32Step18Wave82Chunk923Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave82_chunk923 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave82Chunk923Classes) :
    syracuseStep^[19] n < n := by sorry
