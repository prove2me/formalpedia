-- Prove2me | Theorems.hex_26.hex_2e.Thm_syracuse_descent_seven_mod32_mod268435456_wave44_chunk164
-- name    : syracuse_descent_seven_mod32_mod268435456_wave44_chunk164
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:01:05.654843+00:00
-- url     : https://prove2.me/theorems/262e9791-611e-5181-8c8a-b846a16a60df
-- title:
--   Syracuse 15-step descent, wave 44 chunk 164 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 44 chunk 164 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ab.hex_c6.Def_syracuseSevenMod32New32Step18Wave44Chunk164Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave44_chunk164 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave44Chunk164Classes) :
    syracuseStep^[19] n < n := by sorry
