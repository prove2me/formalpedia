-- Prove2me | Theorems.hex_00.hex_32.Thm_syracuse_descent_seven_mod32_mod268435456_wave109_chunk1471
-- name    : syracuse_descent_seven_mod32_mod268435456_wave109_chunk1471
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T14:48:39.374149+00:00
-- url     : https://prove2.me/theorems/0032cdac-5e38-5281-90bd-1c05dcc9e6ac
-- title:
--   Syracuse 15-step descent, wave 109 chunk 1471 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 109 chunk 1471 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_a1.hex_54.Def_syracuseSevenMod32New32Step18Wave109Chunk1471Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave109_chunk1471 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave109Chunk1471Classes) :
    syracuseStep^[19] n < n := by sorry
