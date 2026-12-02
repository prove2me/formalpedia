-- Prove2me | Theorems.hex_41.hex_f1.Thm_syracuse_descent_seven_mod32_mod268435456_wave77_chunk833
-- name    : syracuse_descent_seven_mod32_mod268435456_wave77_chunk833
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T08:52:34.25454+00:00
-- url     : https://prove2.me/theorems/41f10056-04b8-5817-84d7-f69b819d3ccf
-- title:
--   Syracuse 15-step descent, wave 77 chunk 833 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 77 chunk 833 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_42.hex_01.Def_syracuseSevenMod32New32Step18Wave77Chunk833Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave77_chunk833 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave77Chunk833Classes) :
    syracuseStep^[19] n < n := by sorry
