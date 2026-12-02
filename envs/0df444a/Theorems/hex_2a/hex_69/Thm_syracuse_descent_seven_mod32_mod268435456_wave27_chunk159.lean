-- Prove2me | Theorems.hex_2a.hex_69.Thm_syracuse_descent_seven_mod32_mod268435456_wave27_chunk159
-- name    : syracuse_descent_seven_mod32_mod268435456_wave27_chunk159
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:56:37.336083+00:00
-- url     : https://prove2.me/theorems/2a692519-adad-5b5f-bc16-636188878e27
-- title:
--   Syracuse 15-step descent, wave 27 chunk 159 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 27 chunk 159 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_a1.hex_ef.Def_syracuseSevenMod32New30Step14Wave27Chunk159Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave27_chunk159 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave27Chunk159Classes) :
    syracuseStep^[15] n < n := by sorry
