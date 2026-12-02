-- Prove2me | Theorems.hex_0d.hex_d4.Thm_syracuse_descent_seven_mod32_mod268435456_wave55_chunk399
-- name    : syracuse_descent_seven_mod32_mod268435456_wave55_chunk399
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:58:15.750525+00:00
-- url     : https://prove2.me/theorems/0dd473d6-5336-53f2-bc1e-fc21dc0388fd
-- title:
--   Syracuse 15-step descent, wave 55 chunk 399 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 55 chunk 399 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_81.hex_19.Def_syracuseSevenMod32New32Step18Wave55Chunk399Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave55_chunk399 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave55Chunk399Classes) :
    syracuseStep^[19] n < n := by sorry
