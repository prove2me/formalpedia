-- Prove2me | Theorems.hex_31.hex_c8.Thm_syracuse_descent_seven_mod32_mod268435456_wave68_chunk647
-- name    : syracuse_descent_seven_mod32_mod268435456_wave68_chunk647
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T07:16:47.921292+00:00
-- url     : https://prove2.me/theorems/31c8acee-8d62-5c47-8e90-64fa2330603a
-- title:
--   Syracuse 15-step descent, wave 68 chunk 647 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 68 chunk 647 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_2b.hex_26.Def_syracuseSevenMod32New32Step18Wave68Chunk647Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave68_chunk647 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave68Chunk647Classes) :
    syracuseStep^[19] n < n := by sorry
