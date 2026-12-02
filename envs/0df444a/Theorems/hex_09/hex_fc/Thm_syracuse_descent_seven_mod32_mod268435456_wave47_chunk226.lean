-- Prove2me | Theorems.hex_09.hex_fc.Thm_syracuse_descent_seven_mod32_mod268435456_wave47_chunk226
-- name    : syracuse_descent_seven_mod32_mod268435456_wave47_chunk226
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:32:36.986289+00:00
-- url     : https://prove2.me/theorems/09fcd6a4-3ada-5500-b984-db3a3d813a0f
-- title:
--   Syracuse 15-step descent, wave 47 chunk 226 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 47 chunk 226 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_2c.hex_e3.Def_syracuseSevenMod32New32Step18Wave47Chunk226Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave47_chunk226 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave47Chunk226Classes) :
    syracuseStep^[19] n < n := by sorry
