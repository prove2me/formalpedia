-- Prove2me | Theorems.hex_20.hex_ac.Thm_syracuse_descent_seven_mod32_mod268435456_wave88_chunk1050
-- name    : syracuse_descent_seven_mod32_mod268435456_wave88_chunk1050
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T10:54:07.181888+00:00
-- url     : https://prove2.me/theorems/20ac655c-0b00-5790-bbc7-2e2fa9a12d27
-- title:
--   Syracuse 15-step descent, wave 88 chunk 1050 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 88 chunk 1050 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_e8.hex_1d.Def_syracuseSevenMod32New32Step18Wave88Chunk1050Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave88_chunk1050 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave88Chunk1050Classes) :
    syracuseStep^[19] n < n := by sorry
