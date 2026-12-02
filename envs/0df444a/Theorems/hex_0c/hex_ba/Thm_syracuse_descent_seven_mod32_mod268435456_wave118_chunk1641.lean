-- Prove2me | Theorems.hex_0c.hex_ba.Thm_syracuse_descent_seven_mod32_mod268435456_wave118_chunk1641
-- name    : syracuse_descent_seven_mod32_mod268435456_wave118_chunk1641
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T16:31:05.740314+00:00
-- url     : https://prove2.me/theorems/0cba28e3-af1f-529e-bf7d-c085b149bef1
-- title:
--   Syracuse 15-step descent, wave 118 chunk 1641 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 118 chunk 1641 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_54.hex_54.Def_syracuseSevenMod32New32Step18Wave118Chunk1641Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave118_chunk1641 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave118Chunk1641Classes) :
    syracuseStep^[19] n < n := by sorry
