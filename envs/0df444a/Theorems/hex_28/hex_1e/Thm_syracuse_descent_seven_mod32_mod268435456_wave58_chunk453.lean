-- Prove2me | Theorems.hex_28.hex_1e.Thm_syracuse_descent_seven_mod32_mod268435456_wave58_chunk453
-- name    : syracuse_descent_seven_mod32_mod268435456_wave58_chunk453
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T05:29:38.502149+00:00
-- url     : https://prove2.me/theorems/281efadd-52d3-5abf-af5d-c95e5cbdcd32
-- title:
--   Syracuse 15-step descent, wave 58 chunk 453 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 58 chunk 453 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_b2.hex_03.Def_syracuseSevenMod32New32Step18Wave58Chunk453Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave58_chunk453 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave58Chunk453Classes) :
    syracuseStep^[19] n < n := by sorry
