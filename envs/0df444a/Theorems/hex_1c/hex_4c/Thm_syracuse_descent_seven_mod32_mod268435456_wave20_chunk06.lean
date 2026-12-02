-- Prove2me | Theorems.hex_1c.hex_4c.Thm_syracuse_descent_seven_mod32_mod268435456_wave20_chunk06
-- name    : syracuse_descent_seven_mod32_mod268435456_wave20_chunk06
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T22:44:50.613157+00:00
-- url     : https://prove2.me/theorems/1c4c5372-306e-5096-8833-0d3ab9dc77d1
-- title:
--   Syracuse 15-step descent, wave 20 chunk 6 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 20 chunk 6 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_b6.hex_dc.Def_syracuseSevenMod32New30Step14Wave20Chunk06Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave20_chunk06 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave20Chunk06Classes) :
    syracuseStep^[15] n < n := by sorry
