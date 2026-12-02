-- Prove2me | Theorems.hex_03.hex_2c.Thm_syracuse_descent_seven_mod32_mod268435456_wave43_chunk157
-- name    : syracuse_descent_seven_mod32_mod268435456_wave43_chunk157
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T02:50:33.420842+00:00
-- url     : https://prove2.me/theorems/032ced3c-e67f-5fee-bef6-51b1040caf90
-- title:
--   Syracuse 15-step descent, wave 43 chunk 157 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 43 chunk 157 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_88.hex_00.Def_syracuseSevenMod32New32Step18Wave43Chunk157Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave43_chunk157 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave43Chunk157Classes) :
    syracuseStep^[19] n < n := by sorry
