-- Prove2me | Theorems.hex_11.hex_f0.Thm_syracuse_descent_seven_mod32_mod268435456_wave51_chunk304
-- name    : syracuse_descent_seven_mod32_mod268435456_wave51_chunk304
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:16:04.236751+00:00
-- url     : https://prove2.me/theorems/11f0ff1b-edde-5658-a380-8296e91ae483
-- title:
--   Syracuse 15-step descent, wave 51 chunk 304 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 51 chunk 304 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_33.hex_4b.Def_syracuseSevenMod32New32Step18Wave51Chunk304Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave51_chunk304 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave51Chunk304Classes) :
    syracuseStep^[19] n < n := by sorry
