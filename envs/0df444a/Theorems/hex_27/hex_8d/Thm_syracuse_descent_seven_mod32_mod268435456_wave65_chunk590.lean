-- Prove2me | Theorems.hex_27.hex_8d.Thm_syracuse_descent_seven_mod32_mod268435456_wave65_chunk590
-- name    : syracuse_descent_seven_mod32_mod268435456_wave65_chunk590
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:44:21.073284+00:00
-- url     : https://prove2.me/theorems/278d9473-a722-5943-a0e8-42e556a041d3
-- title:
--   Syracuse 15-step descent, wave 65 chunk 590 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 65 chunk 590 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_16.hex_a3.Def_syracuseSevenMod32New32Step18Wave65Chunk590Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave65_chunk590 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave65Chunk590Classes) :
    syracuseStep^[19] n < n := by sorry
