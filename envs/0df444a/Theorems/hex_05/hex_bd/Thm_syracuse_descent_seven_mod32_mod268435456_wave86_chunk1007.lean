-- Prove2me | Theorems.hex_05.hex_bd.Thm_syracuse_descent_seven_mod32_mod268435456_wave86_chunk1007
-- name    : syracuse_descent_seven_mod32_mod268435456_wave86_chunk1007
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T10:30:50.023157+00:00
-- url     : https://prove2.me/theorems/05bd6c2b-dd05-5b31-8567-5d0cde8e6e4a
-- title:
--   Syracuse 15-step descent, wave 86 chunk 1007 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 86 chunk 1007 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_7d.hex_03.Def_syracuseSevenMod32New32Step18Wave86Chunk1007Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave86_chunk1007 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave86Chunk1007Classes) :
    syracuseStep^[19] n < n := by sorry
