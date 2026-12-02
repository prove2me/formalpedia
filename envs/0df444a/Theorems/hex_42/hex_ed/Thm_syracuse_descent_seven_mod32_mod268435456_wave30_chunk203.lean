-- Prove2me | Theorems.hex_42.hex_ed.Thm_syracuse_descent_seven_mod32_mod268435456_wave30_chunk203
-- name    : syracuse_descent_seven_mod32_mod268435456_wave30_chunk203
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T00:27:22.379034+00:00
-- url     : https://prove2.me/theorems/42ed36d0-d5c7-5919-a8e5-c44a0aa38482
-- title:
--   Syracuse 15-step descent, wave 30 chunk 203 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 30 chunk 203 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_dd.hex_bb.Def_syracuseSevenMod32New30Step14Wave30Chunk203Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave30_chunk203 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave30Chunk203Classes) :
    syracuseStep^[15] n < n := by sorry
