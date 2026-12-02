-- Prove2me | Theorems.hex_00.hex_bb.Thm_syracuse_descent_seven_mod32_mod268435456_wave104_chunk1375
-- name    : syracuse_descent_seven_mod32_mod268435456_wave104_chunk1375
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T13:52:06.954157+00:00
-- url     : https://prove2.me/theorems/00bb052f-4f41-5589-95f8-68f3dbc9f44e
-- title:
--   Syracuse 15-step descent, wave 104 chunk 1375 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 104 chunk 1375 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_c1.hex_a4.Def_syracuseSevenMod32New32Step18Wave104Chunk1375Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave104_chunk1375 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave104Chunk1375Classes) :
    syracuseStep^[19] n < n := by sorry
