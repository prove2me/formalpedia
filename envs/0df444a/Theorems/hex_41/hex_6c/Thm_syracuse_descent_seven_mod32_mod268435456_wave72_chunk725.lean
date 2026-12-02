-- Prove2me | Theorems.hex_41.hex_6c.Thm_syracuse_descent_seven_mod32_mod268435456_wave72_chunk725
-- name    : syracuse_descent_seven_mod32_mod268435456_wave72_chunk725
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T08:00:05.953425+00:00
-- url     : https://prove2.me/theorems/416ca36e-1024-5f66-afac-73de3845553e
-- title:
--   Syracuse 15-step descent, wave 72 chunk 725 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 72 chunk 725 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_35.hex_d1.Def_syracuseSevenMod32New32Step18Wave72Chunk725Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave72_chunk725 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave72Chunk725Classes) :
    syracuseStep^[19] n < n := by sorry
