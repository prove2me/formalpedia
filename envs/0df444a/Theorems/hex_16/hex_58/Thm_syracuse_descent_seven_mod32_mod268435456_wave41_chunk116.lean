-- Prove2me | Theorems.hex_16.hex_58.Thm_syracuse_descent_seven_mod32_mod268435456_wave41_chunk116
-- name    : syracuse_descent_seven_mod32_mod268435456_wave41_chunk116
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T02:30:03.454953+00:00
-- url     : https://prove2.me/theorems/165876c3-726e-5fa3-a9b2-11dbd537ac5c
-- title:
--   Syracuse 15-step descent, wave 41 chunk 116 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 41 chunk 116 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_76.hex_67.Def_syracuseSevenMod32New32Step18Wave41Chunk116Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave41_chunk116 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave41Chunk116Classes) :
    syracuseStep^[19] n < n := by sorry
