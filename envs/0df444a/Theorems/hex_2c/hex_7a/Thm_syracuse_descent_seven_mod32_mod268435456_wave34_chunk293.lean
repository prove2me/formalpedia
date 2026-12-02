-- Prove2me | Theorems.hex_2c.hex_7a.Thm_syracuse_descent_seven_mod32_mod268435456_wave34_chunk293
-- name    : syracuse_descent_seven_mod32_mod268435456_wave34_chunk293
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T01:11:03.292542+00:00
-- url     : https://prove2.me/theorems/2c7aa12a-cb00-5329-8ff9-b5bff9a6aaee
-- title:
--   Syracuse 15-step descent, wave 34 chunk 293 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 34 chunk 293 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f8.hex_9f.Def_syracuseSevenMod32New30Step14Wave34Chunk293Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave34_chunk293 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave34Chunk293Classes) :
    syracuseStep^[15] n < n := by sorry
