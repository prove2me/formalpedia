-- Prove2me | Theorems.hex_37.hex_4f.Thm_syracuse_descent_seven_mod32_mod268435456_wave31_chunk229
-- name    : syracuse_descent_seven_mod32_mod268435456_wave31_chunk229
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T00:38:05.860561+00:00
-- url     : https://prove2.me/theorems/374f9104-1aa0-53f9-9ac9-7936bf8ece60
-- title:
--   Syracuse 15-step descent, wave 31 chunk 229 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 31 chunk 229 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_9d.hex_92.Def_syracuseSevenMod32New30Step14Wave31Chunk229Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave31_chunk229 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave31Chunk229Classes) :
    syracuseStep^[15] n < n := by sorry
