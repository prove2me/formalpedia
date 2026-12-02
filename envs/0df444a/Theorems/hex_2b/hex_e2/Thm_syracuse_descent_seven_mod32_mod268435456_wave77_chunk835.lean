-- Prove2me | Theorems.hex_2b.hex_e2.Thm_syracuse_descent_seven_mod32_mod268435456_wave77_chunk835
-- name    : syracuse_descent_seven_mod32_mod268435456_wave77_chunk835
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T08:52:34.033366+00:00
-- url     : https://prove2.me/theorems/2be2028c-2d6f-558f-9394-d52247da080c
-- title:
--   Syracuse 15-step descent, wave 77 chunk 835 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 77 chunk 835 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_d8.hex_f8.Def_syracuseSevenMod32New32Step18Wave77Chunk835Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave77_chunk835 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave77Chunk835Classes) :
    syracuseStep^[19] n < n := by sorry
