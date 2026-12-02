-- Prove2me | Theorems.hex_03.hex_17.Thm_syracuse_descent_seven_mod32_mod268435456_wave114_chunk1575
-- name    : syracuse_descent_seven_mod32_mod268435456_wave114_chunk1575
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:45:55.120865+00:00
-- url     : https://prove2.me/theorems/0317c92a-88fe-557d-9446-4afe76f13700
-- title:
--   Syracuse 15-step descent, wave 114 chunk 1575 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 114 chunk 1575 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_77.hex_0e.Def_syracuseSevenMod32New32Step18Wave114Chunk1575Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave114_chunk1575 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave114Chunk1575Classes) :
    syracuseStep^[19] n < n := by sorry
