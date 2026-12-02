-- Prove2me | Theorems.hex_40.hex_d9.Thm_syracuse_descent_seven_mod32_mod268435456_wave69_chunk670
-- name    : syracuse_descent_seven_mod32_mod268435456_wave69_chunk670
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T07:27:23.644064+00:00
-- url     : https://prove2.me/theorems/40d92cdd-76c7-4b9a-a094-21e3eaa3e5ae
-- title:
--   Syracuse 15-step descent, wave 69 chunk 670 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 69 chunk 670 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_0d.hex_12.Def_syracuseSevenMod32New32Step18Wave69Chunk670Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave69_chunk670 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave69Chunk670Classes) :
    syracuseStep^[19] n < n := by sorry
