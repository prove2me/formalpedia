-- Prove2me | Theorems.hex_0e.hex_17.Thm_syracuse_descent_seven_mod32_mod268435456_wave51_chunk308
-- name    : syracuse_descent_seven_mod32_mod268435456_wave51_chunk308
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:16:04.738123+00:00
-- url     : https://prove2.me/theorems/0e17d995-ce19-5a7d-8047-c4e785238611
-- title:
--   Syracuse 15-step descent, wave 51 chunk 308 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 51 chunk 308 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_01.hex_60.Def_syracuseSevenMod32New32Step18Wave51Chunk308Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave51_chunk308 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave51Chunk308Classes) :
    syracuseStep^[19] n < n := by sorry
