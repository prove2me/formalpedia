-- Prove2me | Theorems.hex_43.hex_23.Thm_syracuse_descent_seven_mod32_mod268435456_wave111_chunk1507
-- name    : syracuse_descent_seven_mod32_mod268435456_wave111_chunk1507
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:11:52.653183+00:00
-- url     : https://prove2.me/theorems/4323c91b-22ba-593a-bd47-2b3492739f5e
-- title:
--   Syracuse 15-step descent, wave 111 chunk 1507 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 111 chunk 1507 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_cf.hex_65.Def_syracuseSevenMod32New32Step18Wave111Chunk1507Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave111_chunk1507 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave111Chunk1507Classes) :
    syracuseStep^[19] n < n := by sorry
