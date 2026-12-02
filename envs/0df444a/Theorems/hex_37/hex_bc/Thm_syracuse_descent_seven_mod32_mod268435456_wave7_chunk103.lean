-- Prove2me | Theorems.hex_37.hex_bc.Thm_syracuse_descent_seven_mod32_mod268435456_wave7_chunk103
-- name    : syracuse_descent_seven_mod32_mod268435456_wave7_chunk103
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:46:37.316776+00:00
-- url     : https://prove2.me/theorems/37bc9c71-46a1-5839-bc05-944c371083f8
-- title:
--   Syracuse 15-step descent, wave 7 chunk 103 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 7 chunk 103 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_52.hex_43.Def_syracuseSevenMod32New28Step14Wave7Chunk103Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave7_chunk103 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave7Chunk103Classes) :
    syracuseStep^[15] n < n := by sorry
