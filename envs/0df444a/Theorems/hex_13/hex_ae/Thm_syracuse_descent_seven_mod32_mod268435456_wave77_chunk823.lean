-- Prove2me | Theorems.hex_13.hex_ae.Thm_syracuse_descent_seven_mod32_mod268435456_wave77_chunk823
-- name    : syracuse_descent_seven_mod32_mod268435456_wave77_chunk823
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T08:52:32.175904+00:00
-- url     : https://prove2.me/theorems/13ae36eb-1519-5094-8923-48f85bf69298
-- title:
--   Syracuse 15-step descent, wave 77 chunk 823 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 77 chunk 823 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_7b.hex_7c.Def_syracuseSevenMod32New32Step18Wave77Chunk823Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave77_chunk823 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave77Chunk823Classes) :
    syracuseStep^[19] n < n := by sorry
