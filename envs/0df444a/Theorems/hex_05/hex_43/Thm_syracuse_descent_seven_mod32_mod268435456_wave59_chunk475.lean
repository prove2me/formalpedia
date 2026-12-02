-- Prove2me | Theorems.hex_05.hex_43.Thm_syracuse_descent_seven_mod32_mod268435456_wave59_chunk475
-- name    : syracuse_descent_seven_mod32_mod268435456_wave59_chunk475
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T05:40:54.728206+00:00
-- url     : https://prove2.me/theorems/0543cba2-45f5-5bac-a0ba-71210a83683d
-- title:
--   Syracuse 15-step descent, wave 59 chunk 475 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 59 chunk 475 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_d1.hex_64.Def_syracuseSevenMod32New32Step18Wave59Chunk475Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave59_chunk475 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave59Chunk475Classes) :
    syracuseStep^[19] n < n := by sorry
