-- Prove2me | Theorems.hex_04.hex_7e.Thm_syracuse_descent_seven_mod32_mod268435456_wave104_chunk1369
-- name    : syracuse_descent_seven_mod32_mod268435456_wave104_chunk1369
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T13:52:04.776779+00:00
-- url     : https://prove2.me/theorems/047e30d8-e604-57d7-8025-2229f4f5b9ba
-- title:
--   Syracuse 15-step descent, wave 104 chunk 1369 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 104 chunk 1369 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_fd.hex_dc.Def_syracuseSevenMod32New32Step18Wave104Chunk1369Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave104_chunk1369 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave104Chunk1369Classes) :
    syracuseStep^[19] n < n := by sorry
