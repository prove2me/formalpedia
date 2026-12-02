-- Prove2me | Theorems.hex_0e.hex_f8.Thm_syracuse_descent_seven_mod32_mod268435456_wave72_chunk729
-- name    : syracuse_descent_seven_mod32_mod268435456_wave72_chunk729
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T08:00:06.245395+00:00
-- url     : https://prove2.me/theorems/0ef8be12-d8a2-5b82-ae26-48b5d580d209
-- title:
--   Syracuse 15-step descent, wave 72 chunk 729 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 72 chunk 729 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_32.hex_85.Def_syracuseSevenMod32New32Step18Wave72Chunk729Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave72_chunk729 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave72Chunk729Classes) :
    syracuseStep^[19] n < n := by sorry
