-- Prove2me | Theorems.hex_0e.hex_70.Thm_syracuse_descent_seven_mod32_mod268435456_wave42_chunk139
-- name    : syracuse_descent_seven_mod32_mod268435456_wave42_chunk139
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T02:40:17.289041+00:00
-- url     : https://prove2.me/theorems/0e7095c6-278b-5a6e-b452-0a3b7a64c95e
-- title:
--   Syracuse 15-step descent, wave 42 chunk 139 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 42 chunk 139 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_19.hex_46.Def_syracuseSevenMod32New32Step18Wave42Chunk139Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave42_chunk139 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave42Chunk139Classes) :
    syracuseStep^[19] n < n := by sorry
