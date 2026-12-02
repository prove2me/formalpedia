-- Prove2me | Theorems.hex_3c.hex_05.Thm_syracuse_descent_seven_mod32_mod268435456_wave56_chunk408
-- name    : syracuse_descent_seven_mod32_mod268435456_wave56_chunk408
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T05:08:40.206444+00:00
-- url     : https://prove2.me/theorems/3c0563d8-1318-524b-8057-9b901cb1e1d3
-- title:
--   Syracuse 15-step descent, wave 56 chunk 408 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 56 chunk 408 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_14.hex_41.Def_syracuseSevenMod32New32Step18Wave56Chunk408Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave56_chunk408 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave56Chunk408Classes) :
    syracuseStep^[19] n < n := by sorry
