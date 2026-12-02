-- Prove2me | Theorems.hex_07.hex_bc.Thm_syracuse_descent_seven_mod32_mod268435456_wave20_chunk01
-- name    : syracuse_descent_seven_mod32_mod268435456_wave20_chunk01
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T22:44:49.079583+00:00
-- url     : https://prove2.me/theorems/07bcc94d-a2a3-500f-8367-5a84fa98192b
-- title:
--   Syracuse 15-step descent, wave 20 chunk 1 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 20 chunk 1 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_4d.hex_74.Def_syracuseSevenMod32New30Step14Wave20Chunk01Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave20_chunk01 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave20Chunk01Classes) :
    syracuseStep^[15] n < n := by sorry
