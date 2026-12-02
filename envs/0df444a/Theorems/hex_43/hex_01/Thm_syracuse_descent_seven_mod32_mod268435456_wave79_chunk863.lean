-- Prove2me | Theorems.hex_43.hex_01.Thm_syracuse_descent_seven_mod32_mod268435456_wave79_chunk863
-- name    : syracuse_descent_seven_mod32_mod268435456_wave79_chunk863
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:14:23.138983+00:00
-- url     : https://prove2.me/theorems/43014a7e-e760-5663-ba06-edd2ce481739
-- title:
--   Syracuse 15-step descent, wave 79 chunk 863 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 79 chunk 863 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_61.hex_c4.Def_syracuseSevenMod32New32Step18Wave79Chunk863Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave79_chunk863 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave79Chunk863Classes) :
    syracuseStep^[19] n < n := by sorry
