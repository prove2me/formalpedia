-- Prove2me | Theorems.hex_3e.hex_43.Thm_syracuse_descent_seven_mod32_mod268435456_wave60_chunk493
-- name    : syracuse_descent_seven_mod32_mod268435456_wave60_chunk493
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T05:51:23.089593+00:00
-- url     : https://prove2.me/theorems/3e438248-0453-5ae8-a81c-b79b00eb5e4c
-- title:
--   Syracuse 15-step descent, wave 60 chunk 493 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 60 chunk 493 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_73.hex_ec.Def_syracuseSevenMod32New32Step18Wave60Chunk493Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave60_chunk493 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave60Chunk493Classes) :
    syracuseStep^[19] n < n := by sorry
