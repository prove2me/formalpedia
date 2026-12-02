-- Prove2me | Theorems.hex_16.hex_14.Thm_syracuse_descent_seven_mod32_mod268435456_wave7_chunk104
-- name    : syracuse_descent_seven_mod32_mod268435456_wave7_chunk104
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:46:37.436325+00:00
-- url     : https://prove2.me/theorems/1614e81f-04aa-5a0e-89f4-136e32e2c4fa
-- title:
--   Syracuse 15-step descent, wave 7 chunk 104 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 7 chunk 104 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_9c.hex_66.Def_syracuseSevenMod32New28Step14Wave7Chunk104Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave7_chunk104 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave7Chunk104Classes) :
    syracuseStep^[15] n < n := by sorry
