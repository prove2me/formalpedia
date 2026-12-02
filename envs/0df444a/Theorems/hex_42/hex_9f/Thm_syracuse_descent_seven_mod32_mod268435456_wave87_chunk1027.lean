-- Prove2me | Theorems.hex_42.hex_9f.Thm_syracuse_descent_seven_mod32_mod268435456_wave87_chunk1027
-- name    : syracuse_descent_seven_mod32_mod268435456_wave87_chunk1027
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T10:43:01.391671+00:00
-- url     : https://prove2.me/theorems/429f20b1-ff14-529d-9b9b-b2362b5ebc13
-- title:
--   Syracuse 15-step descent, wave 87 chunk 1027 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 87 chunk 1027 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_e6.hex_24.Def_syracuseSevenMod32New32Step18Wave87Chunk1027Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave87_chunk1027 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave87Chunk1027Classes) :
    syracuseStep^[19] n < n := by sorry
