-- Prove2me | Theorems.hex_15.hex_f3.Thm_syracuse_descent_seven_mod32_mod268435456_wave31_chunk225
-- name    : syracuse_descent_seven_mod32_mod268435456_wave31_chunk225
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T00:38:04.417239+00:00
-- url     : https://prove2.me/theorems/15f35905-df7f-51db-8539-b608aed308ff
-- title:
--   Syracuse 15-step descent, wave 31 chunk 225 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 31 chunk 225 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_dc.hex_96.Def_syracuseSevenMod32New30Step14Wave31Chunk225Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave31_chunk225 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave31Chunk225Classes) :
    syracuseStep^[15] n < n := by sorry
