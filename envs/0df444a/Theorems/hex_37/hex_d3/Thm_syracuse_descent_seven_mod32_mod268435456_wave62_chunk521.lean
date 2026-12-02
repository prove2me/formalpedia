-- Prove2me | Theorems.hex_37.hex_d3.Thm_syracuse_descent_seven_mod32_mod268435456_wave62_chunk521
-- name    : syracuse_descent_seven_mod32_mod268435456_wave62_chunk521
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:12:41.897915+00:00
-- url     : https://prove2.me/theorems/37d3079e-ea68-5d50-9e16-8a954c06bcfd
-- title:
--   Syracuse 15-step descent, wave 62 chunk 521 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 62 chunk 521 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_81.hex_3f.Def_syracuseSevenMod32New32Step18Wave62Chunk521Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave62_chunk521 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave62Chunk521Classes) :
    syracuseStep^[19] n < n := by sorry
