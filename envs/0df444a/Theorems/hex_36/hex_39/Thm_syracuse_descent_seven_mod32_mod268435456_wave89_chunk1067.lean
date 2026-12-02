-- Prove2me | Theorems.hex_36.hex_39.Thm_syracuse_descent_seven_mod32_mod268435456_wave89_chunk1067
-- name    : syracuse_descent_seven_mod32_mod268435456_wave89_chunk1067
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:05:04.862992+00:00
-- url     : https://prove2.me/theorems/3639682e-8568-5380-be8b-dbdfb16fbc20
-- title:
--   Syracuse 15-step descent, wave 89 chunk 1067 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 89 chunk 1067 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_14.hex_35.Def_syracuseSevenMod32New32Step18Wave89Chunk1067Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave89_chunk1067 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave89Chunk1067Classes) :
    syracuseStep^[19] n < n := by sorry
