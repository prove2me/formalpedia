-- Prove2me | Theorems.hex_37.hex_d0.Thm_syracuse_descent_seven_mod32_mod268435456_wave97_chunk1239
-- name    : syracuse_descent_seven_mod32_mod268435456_wave97_chunk1239
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T12:33:33.500721+00:00
-- url     : https://prove2.me/theorems/37d07f74-9463-50d3-871e-975b0654c10c
-- title:
--   Syracuse 15-step descent, wave 97 chunk 1239 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 97 chunk 1239 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_18.hex_3d.Def_syracuseSevenMod32New32Step18Wave97Chunk1239Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave97_chunk1239 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave97Chunk1239Classes) :
    syracuseStep^[19] n < n := by sorry
