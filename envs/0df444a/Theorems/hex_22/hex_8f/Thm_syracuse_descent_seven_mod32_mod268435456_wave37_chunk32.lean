-- Prove2me | Theorems.hex_22.hex_8f.Thm_syracuse_descent_seven_mod32_mod268435456_wave37_chunk32
-- name    : syracuse_descent_seven_mod32_mod268435456_wave37_chunk32
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T01:48:08.500478+00:00
-- url     : https://prove2.me/theorems/228f5983-3e41-5ca0-8b40-0dad46adf111
-- title:
--   Syracuse 15-step descent, wave 37 chunk 32 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 37 chunk 32 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_50.hex_e2.Def_syracuseSevenMod32New32Step18Wave37Chunk32Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave37_chunk32 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave37Chunk32Classes) :
    syracuseStep^[19] n < n := by sorry
