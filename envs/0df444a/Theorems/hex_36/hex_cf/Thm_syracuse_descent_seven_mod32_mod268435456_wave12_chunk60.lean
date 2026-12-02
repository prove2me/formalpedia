-- Prove2me | Theorems.hex_36.hex_cf.Thm_syracuse_descent_seven_mod32_mod268435456_wave12_chunk60
-- name    : syracuse_descent_seven_mod32_mod268435456_wave12_chunk60
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T21:12:50.621165+00:00
-- url     : https://prove2.me/theorems/36cf597c-687e-5969-ab8a-7795558be8d3
-- title:
--   Syracuse 15-step descent, wave 12 chunk 60 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 12 chunk 60 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_d3.hex_f2.Def_syracuseSevenMod32New28Step16Wave12Chunk60Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave12_chunk60 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave12Chunk60Classes) :
    syracuseStep^[17] n < n := by sorry
