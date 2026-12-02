-- Prove2me | Theorems.hex_30.hex_f0.Thm_syracuse_descent_seven_mod32_mod268435456_wave59_chunk479
-- name    : syracuse_descent_seven_mod32_mod268435456_wave59_chunk479
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T05:40:55.409267+00:00
-- url     : https://prove2.me/theorems/30f0df64-4824-55ab-bcf4-788727160c31
-- title:
--   Syracuse 15-step descent, wave 59 chunk 479 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 59 chunk 479 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_63.hex_4b.Def_syracuseSevenMod32New32Step18Wave59Chunk479Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave59_chunk479 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave59Chunk479Classes) :
    syracuseStep^[19] n < n := by sorry
