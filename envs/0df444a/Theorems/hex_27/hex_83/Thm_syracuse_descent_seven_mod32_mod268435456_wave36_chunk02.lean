-- Prove2me | Theorems.hex_27.hex_83.Thm_syracuse_descent_seven_mod32_mod268435456_wave36_chunk02
-- name    : syracuse_descent_seven_mod32_mod268435456_wave36_chunk02
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T01:37:34.843161+00:00
-- url     : https://prove2.me/theorems/278328cd-ac8e-5881-a366-83d003b17229
-- title:
--   Syracuse 15-step descent, wave 36 chunk 2 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 36 chunk 2 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_87.hex_c4.Def_syracuseSevenMod32New32Step18Wave36Chunk02Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave36_chunk02 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave36Chunk02Classes) :
    syracuseStep^[19] n < n := by sorry
