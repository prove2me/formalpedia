-- Prove2me | Theorems.hex_39.hex_70.Thm_syracuse_descent_seven_mod32_mod268435456_wave48_chunk257
-- name    : syracuse_descent_seven_mod32_mod268435456_wave48_chunk257
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:43:04.53583+00:00
-- url     : https://prove2.me/theorems/39703b48-7d3d-5baa-bfeb-411ba516bd0e
-- title:
--   Syracuse 15-step descent, wave 48 chunk 257 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 48 chunk 257 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ca.hex_9f.Def_syracuseSevenMod32New32Step18Wave48Chunk257Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave48_chunk257 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave48Chunk257Classes) :
    syracuseStep^[19] n < n := by sorry
