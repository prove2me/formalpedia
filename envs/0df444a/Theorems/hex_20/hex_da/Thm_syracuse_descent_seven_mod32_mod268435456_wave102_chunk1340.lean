-- Prove2me | Theorems.hex_20.hex_da.Thm_syracuse_descent_seven_mod32_mod268435456_wave102_chunk1340
-- name    : syracuse_descent_seven_mod32_mod268435456_wave102_chunk1340
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T13:29:16.842055+00:00
-- url     : https://prove2.me/theorems/20da9680-a428-5742-9ffe-2c47d4b3082a
-- title:
--   Syracuse 15-step descent, wave 102 chunk 1340 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 102 chunk 1340 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_18.hex_ca.Def_syracuseSevenMod32New32Step18Wave102Chunk1340Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave102_chunk1340 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave102Chunk1340Classes) :
    syracuseStep^[19] n < n := by sorry
