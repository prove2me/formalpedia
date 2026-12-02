-- Prove2me | Theorems.hex_1e.hex_09.Thm_syracuse_descent_seven_mod32_mod268435456_wave94_chunk1166
-- name    : syracuse_descent_seven_mod32_mod268435456_wave94_chunk1166
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:59:35.272569+00:00
-- url     : https://prove2.me/theorems/1e0905d7-7c73-557b-9418-d7c5f93e1b30
-- title:
--   Syracuse 15-step descent, wave 94 chunk 1166 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 94 chunk 1166 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_12.hex_89.Def_syracuseSevenMod32New32Step18Wave94Chunk1166Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave94_chunk1166 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave94Chunk1166Classes) :
    syracuseStep^[19] n < n := by sorry
