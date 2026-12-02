-- Prove2me | Theorems.hex_48.hex_58.Thm_syracuse_descent_seven_mod32_mod268435456_wave72_chunk731
-- name    : syracuse_descent_seven_mod32_mod268435456_wave72_chunk731
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T08:00:06.43514+00:00
-- url     : https://prove2.me/theorems/48587edd-cb57-5434-b614-ce9e7d453dd6
-- title:
--   Syracuse 15-step descent, wave 72 chunk 731 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 72 chunk 731 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_b8.hex_19.Def_syracuseSevenMod32New32Step18Wave72Chunk731Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave72_chunk731 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave72Chunk731Classes) :
    syracuseStep^[19] n < n := by sorry
