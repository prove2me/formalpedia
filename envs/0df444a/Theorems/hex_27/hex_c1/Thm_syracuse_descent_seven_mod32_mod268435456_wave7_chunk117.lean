-- Prove2me | Theorems.hex_27.hex_c1.Thm_syracuse_descent_seven_mod32_mod268435456_wave7_chunk117
-- name    : syracuse_descent_seven_mod32_mod268435456_wave7_chunk117
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T19:46:38.198934+00:00
-- url     : https://prove2.me/theorems/27c1f934-0023-59bf-885f-f18414619491
-- title:
--   Syracuse 15-step descent, wave 7 chunk 117 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 7 chunk 117 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_bc.hex_ab.Def_syracuseSevenMod32New28Step14Wave7Chunk117Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave7_chunk117 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step14Wave7Chunk117Classes) :
    syracuseStep^[15] n < n := by sorry
