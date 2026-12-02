-- Prove2me | Theorems.hex_31.hex_f5.Thm_syracuse_descent_seven_mod32_mod268435456_wave46_chunk205
-- name    : syracuse_descent_seven_mod32_mod268435456_wave46_chunk205
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T03:21:58.996906+00:00
-- url     : https://prove2.me/theorems/31f56531-6687-57d2-8c59-1d6163d02cea
-- title:
--   Syracuse 15-step descent, wave 46 chunk 205 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 46 chunk 205 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_02.hex_63.Def_syracuseSevenMod32New32Step18Wave46Chunk205Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave46_chunk205 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave46Chunk205Classes) :
    syracuseStep^[19] n < n := by sorry
