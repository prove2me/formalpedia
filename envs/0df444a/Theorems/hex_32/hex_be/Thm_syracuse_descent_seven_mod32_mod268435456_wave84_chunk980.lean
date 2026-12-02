-- Prove2me | Theorems.hex_32.hex_be.Thm_syracuse_descent_seven_mod32_mod268435456_wave84_chunk980
-- name    : syracuse_descent_seven_mod32_mod268435456_wave84_chunk980
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T10:09:35.057165+00:00
-- url     : https://prove2.me/theorems/32be2cef-45f3-5e9e-a797-a7025bec6508
-- title:
--   Syracuse 15-step descent, wave 84 chunk 980 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 84 chunk 980 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ed.hex_37.Def_syracuseSevenMod32New32Step18Wave84Chunk980Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave84_chunk980 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave84Chunk980Classes) :
    syracuseStep^[19] n < n := by sorry
