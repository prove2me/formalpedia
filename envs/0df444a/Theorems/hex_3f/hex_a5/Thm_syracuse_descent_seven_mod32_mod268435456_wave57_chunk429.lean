-- Prove2me | Theorems.hex_3f.hex_a5.Thm_syracuse_descent_seven_mod32_mod268435456_wave57_chunk429
-- name    : syracuse_descent_seven_mod32_mod268435456_wave57_chunk429
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T05:19:16.730292+00:00
-- url     : https://prove2.me/theorems/3fa535ee-7617-56cd-a15b-4dcbe058fcca
-- title:
--   Syracuse 15-step descent, wave 57 chunk 429 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 57 chunk 429 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_1d.hex_94.Def_syracuseSevenMod32New32Step18Wave57Chunk429Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave57_chunk429 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave57Chunk429Classes) :
    syracuseStep^[19] n < n := by sorry
