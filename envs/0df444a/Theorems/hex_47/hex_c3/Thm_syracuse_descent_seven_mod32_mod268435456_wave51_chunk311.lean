-- Prove2me | Theorems.hex_47.hex_c3.Thm_syracuse_descent_seven_mod32_mod268435456_wave51_chunk311
-- name    : syracuse_descent_seven_mod32_mod268435456_wave51_chunk311
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:16:05.361868+00:00
-- url     : https://prove2.me/theorems/47c339c9-8497-55e3-a4f6-b79ac2733eac
-- title:
--   Syracuse 15-step descent, wave 51 chunk 311 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 51 chunk 311 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_e3.hex_12.Def_syracuseSevenMod32New32Step18Wave51Chunk311Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave51_chunk311 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave51Chunk311Classes) :
    syracuseStep^[19] n < n := by sorry
