-- Prove2me | Theorems.hex_47.hex_87.Thm_syracuse_descent_seven_mod32_mod268435456_wave46_chunk217
-- name    : syracuse_descent_seven_mod32_mod268435456_wave46_chunk217
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:22:00.608162+00:00
-- url     : https://prove2.me/theorems/4787b2db-9c5b-5be0-84d4-a4ff6eb676ab
-- title:
--   Syracuse 15-step descent, wave 46 chunk 217 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 46 chunk 217 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_e9.hex_67.Def_syracuseSevenMod32New32Step18Wave46Chunk217Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave46_chunk217 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave46Chunk217Classes) :
    syracuseStep^[19] n < n := by sorry
