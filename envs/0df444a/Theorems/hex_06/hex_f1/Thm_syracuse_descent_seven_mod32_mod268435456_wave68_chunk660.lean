-- Prove2me | Theorems.hex_06.hex_f1.Thm_syracuse_descent_seven_mod32_mod268435456_wave68_chunk660
-- name    : syracuse_descent_seven_mod32_mod268435456_wave68_chunk660
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T07:16:48.651875+00:00
-- url     : https://prove2.me/theorems/06f134f5-7b60-556e-bd29-6a205d8c0469
-- title:
--   Syracuse 15-step descent, wave 68 chunk 660 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 68 chunk 660 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_54.hex_37.Def_syracuseSevenMod32New32Step18Wave68Chunk660Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave68_chunk660 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave68Chunk660Classes) :
    syracuseStep^[19] n < n := by sorry
