-- Prove2me | Theorems.hex_19.hex_28.Thm_syracuse_descent_seven_mod32_mod268435456_wave71_chunk709
-- name    : syracuse_descent_seven_mod32_mod268435456_wave71_chunk709
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T07:49:30.507352+00:00
-- url     : https://prove2.me/theorems/1928bd4b-14b5-5d90-8fdb-0b816a7a32b8
-- title:
--   Syracuse 15-step descent, wave 71 chunk 709 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 71 chunk 709 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_78.hex_5b.Def_syracuseSevenMod32New32Step18Wave71Chunk709Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave71_chunk709 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave71Chunk709Classes) :
    syracuseStep^[19] n < n := by sorry
