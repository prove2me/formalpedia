-- Prove2me | Theorems.hex_0a.hex_e7.Thm_syracuse_descent_seven_mod32_mod268435456_wave24_chunk99
-- name    : syracuse_descent_seven_mod32_mod268435456_wave24_chunk99
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:26:35.70329+00:00
-- url     : https://prove2.me/theorems/0ae79a76-759f-58bf-9f17-668f05a5ee75
-- title:
--   Syracuse 15-step descent, wave 24 chunk 99 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 24 chunk 99 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_1b.hex_68.Def_syracuseSevenMod32New30Step14Wave24Chunk99Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave24_chunk99 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave24Chunk99Classes) :
    syracuseStep^[15] n < n := by sorry
