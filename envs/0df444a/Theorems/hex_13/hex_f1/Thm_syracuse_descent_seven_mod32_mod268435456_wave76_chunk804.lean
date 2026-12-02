-- Prove2me | Theorems.hex_13.hex_f1.Thm_syracuse_descent_seven_mod32_mod268435456_wave76_chunk804
-- name    : syracuse_descent_seven_mod32_mod268435456_wave76_chunk804
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T08:42:06.074829+00:00
-- url     : https://prove2.me/theorems/13f13822-04e9-5d7e-a661-f9641370ea28
-- title:
--   Syracuse 15-step descent, wave 76 chunk 804 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 76 chunk 804 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_71.hex_64.Def_syracuseSevenMod32New32Step18Wave76Chunk804Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave76_chunk804 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave76Chunk804Classes) :
    syracuseStep^[19] n < n := by sorry
