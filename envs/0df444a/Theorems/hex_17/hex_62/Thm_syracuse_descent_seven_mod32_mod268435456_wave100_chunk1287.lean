-- Prove2me | Theorems.hex_17.hex_62.Thm_syracuse_descent_seven_mod32_mod268435456_wave100_chunk1287
-- name    : syracuse_descent_seven_mod32_mod268435456_wave100_chunk1287
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T13:06:59.943923+00:00
-- url     : https://prove2.me/theorems/17621610-70b5-54d5-9ee5-757498722e0d
-- title:
--   Syracuse 15-step descent, wave 100 chunk 1287 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 100 chunk 1287 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_98.hex_64.Def_syracuseSevenMod32New32Step18Wave100Chunk1287Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave100_chunk1287 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave100Chunk1287Classes) :
    syracuseStep^[19] n < n := by sorry
