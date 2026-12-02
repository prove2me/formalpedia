-- Prove2me | Theorems.hex_28.hex_89.Thm_syracuse_descent_seven_mod32_mod268435456_wave27_chunk146
-- name    : syracuse_descent_seven_mod32_mod268435456_wave27_chunk146
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:56:36.349747+00:00
-- url     : https://prove2.me/theorems/28890aea-8339-534e-b6aa-79c2ea3e6847
-- title:
--   Syracuse 15-step descent, wave 27 chunk 146 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 27 chunk 146 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_fb.hex_7d.Def_syracuseSevenMod32New30Step14Wave27Chunk146Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave27_chunk146 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave27Chunk146Classes) :
    syracuseStep^[15] n < n := by sorry
