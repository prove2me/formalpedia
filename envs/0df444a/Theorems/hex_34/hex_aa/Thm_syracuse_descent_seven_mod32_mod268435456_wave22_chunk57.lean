-- Prove2me | Theorems.hex_34.hex_aa.Thm_syracuse_descent_seven_mod32_mod268435456_wave22_chunk57
-- name    : syracuse_descent_seven_mod32_mod268435456_wave22_chunk57
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:06:56.106164+00:00
-- url     : https://prove2.me/theorems/34aa74dd-c792-5cff-a52d-c7e26ca9a944
-- title:
--   Syracuse 15-step descent, wave 22 chunk 57 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 22 chunk 57 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_c3.hex_d9.Def_syracuseSevenMod32New30Step14Wave22Chunk57Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave22_chunk57 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave22Chunk57Classes) :
    syracuseStep^[15] n < n := by sorry
