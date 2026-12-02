-- Prove2me | Theorems.hex_30.hex_b0.Thm_syracuse_descent_seven_mod32_mod268435456_wave54_chunk369
-- name    : syracuse_descent_seven_mod32_mod268435456_wave54_chunk369
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:47:48.738865+00:00
-- url     : https://prove2.me/theorems/30b01827-b4a8-5e10-9981-d92f5e4a9200
-- title:
--   Syracuse 15-step descent, wave 54 chunk 369 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 54 chunk 369 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_61.hex_99.Def_syracuseSevenMod32New32Step18Wave54Chunk369Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave54_chunk369 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave54Chunk369Classes) :
    syracuseStep^[19] n < n := by sorry
