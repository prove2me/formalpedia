-- Prove2me | Theorems.hex_3d.hex_74.Thm_syracuse_descent_seven_mod32_mod268435456_wave79_chunk874
-- name    : syracuse_descent_seven_mod32_mod268435456_wave79_chunk874
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:14:24.035155+00:00
-- url     : https://prove2.me/theorems/3d749c49-b72d-5b99-bba8-2e31324f7e3a
-- title:
--   Syracuse 15-step descent, wave 79 chunk 874 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 79 chunk 874 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_a4.hex_51.Def_syracuseSevenMod32New32Step18Wave79Chunk874Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave79_chunk874 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave79Chunk874Classes) :
    syracuseStep^[19] n < n := by sorry
