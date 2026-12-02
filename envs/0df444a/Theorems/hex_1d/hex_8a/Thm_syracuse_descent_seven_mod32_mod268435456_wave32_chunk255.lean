-- Prove2me | Theorems.hex_1d.hex_8a.Thm_syracuse_descent_seven_mod32_mod268435456_wave32_chunk255
-- name    : syracuse_descent_seven_mod32_mod268435456_wave32_chunk255
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T00:48:56.528908+00:00
-- url     : https://prove2.me/theorems/1d8acc84-8ed6-5de3-a4c0-f18ff943fa74
-- title:
--   Syracuse 15-step descent, wave 32 chunk 255 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 32 chunk 255 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_46.hex_af.Def_syracuseSevenMod32New30Step14Wave32Chunk255Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave32_chunk255 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave32Chunk255Classes) :
    syracuseStep^[15] n < n := by sorry
