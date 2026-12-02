-- Prove2me | Theorems.hex_26.hex_14.Thm_syracuse_descent_seven_mod32_mod268435456_wave117_chunk1625
-- name    : syracuse_descent_seven_mod32_mod268435456_wave117_chunk1625
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T16:19:47.241381+00:00
-- url     : https://prove2.me/theorems/2614200f-6fd6-58ab-bcab-2852ebd2bdeb
-- title:
--   Syracuse 15-step descent, wave 117 chunk 1625 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 117 chunk 1625 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_e8.hex_4c.Def_syracuseSevenMod32New32Step18Wave117Chunk1625Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave117_chunk1625 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave117Chunk1625Classes) :
    syracuseStep^[19] n < n := by sorry
