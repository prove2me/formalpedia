-- Prove2me | Theorems.hex_33.hex_de.Thm_syracuse_descent_seven_mod32_mod268435456_wave35_chunk312
-- name    : syracuse_descent_seven_mod32_mod268435456_wave35_chunk312
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T01:22:25.8598+00:00
-- url     : https://prove2.me/theorems/33de0808-f252-53d3-a7bb-7d62e1309075
-- title:
--   Syracuse 15-step descent, wave 35 chunk 312 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 35 chunk 312 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_a5.hex_cb.Def_syracuseSevenMod32New30Step14Wave35Chunk312Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave35_chunk312 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave35Chunk312Classes) :
    syracuseStep^[15] n < n := by sorry
