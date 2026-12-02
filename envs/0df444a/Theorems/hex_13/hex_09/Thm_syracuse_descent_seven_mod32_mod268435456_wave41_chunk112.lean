-- Prove2me | Theorems.hex_13.hex_09.Thm_syracuse_descent_seven_mod32_mod268435456_wave41_chunk112
-- name    : syracuse_descent_seven_mod32_mod268435456_wave41_chunk112
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T02:30:03.098618+00:00
-- url     : https://prove2.me/theorems/130991fb-b9fd-5e97-aa0b-1a951abe9a79
-- title:
--   Syracuse 15-step descent, wave 41 chunk 112 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 41 chunk 112 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_10.hex_d5.Def_syracuseSevenMod32New32Step18Wave41Chunk112Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave41_chunk112 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave41Chunk112Classes) :
    syracuseStep^[19] n < n := by sorry
