-- Prove2me | Theorems.hex_24.hex_93.Thm_syracuse_descent_seven_mod32_mod268435456_wave65_chunk583
-- name    : syracuse_descent_seven_mod32_mod268435456_wave65_chunk583
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:44:20.176246+00:00
-- url     : https://prove2.me/theorems/24939fb3-3fa0-57a4-af08-4203d3e72712
-- title:
--   Syracuse 15-step descent, wave 65 chunk 583 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 65 chunk 583 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_bd.hex_72.Def_syracuseSevenMod32New32Step18Wave65Chunk583Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave65_chunk583 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave65Chunk583Classes) :
    syracuseStep^[19] n < n := by sorry
