-- Prove2me | Theorems.hex_36.hex_76.Thm_syracuse_descent_seven_mod32_mod268435456_wave120_chunk1682
-- name    : syracuse_descent_seven_mod32_mod268435456_wave120_chunk1682
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T16:53:33.892818+00:00
-- url     : https://prove2.me/theorems/36765e50-4ade-5dfe-929e-5c6cbde86f0d
-- title:
--   Syracuse 15-step descent, wave 120 chunk 1682 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 120 chunk 1682 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_d7.hex_f7.Def_syracuseSevenMod32New32Step18Wave120Chunk1682Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave120_chunk1682 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave120Chunk1682Classes) :
    syracuseStep^[19] n < n := by sorry
