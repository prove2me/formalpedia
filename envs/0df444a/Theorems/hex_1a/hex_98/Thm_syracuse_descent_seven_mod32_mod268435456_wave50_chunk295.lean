-- Prove2me | Theorems.hex_1a.hex_98.Thm_syracuse_descent_seven_mod32_mod268435456_wave50_chunk295
-- name    : syracuse_descent_seven_mod32_mod268435456_wave50_chunk295
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:03:51.649053+00:00
-- url     : https://prove2.me/theorems/1a98dddb-d5dc-54ba-b284-161f7bd17e2c
-- title:
--   Syracuse 15-step descent, wave 50 chunk 295 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 50 chunk 295 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_59.hex_02.Def_syracuseSevenMod32New32Step18Wave50Chunk295Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave50_chunk295 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave50Chunk295Classes) :
    syracuseStep^[19] n < n := by sorry
