-- Prove2me | Theorems.hex_0d.hex_23.Thm_syracuse_descent_seven_mod32_mod268435456_wave35_chunk302
-- name    : syracuse_descent_seven_mod32_mod268435456_wave35_chunk302
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T01:22:25.622244+00:00
-- url     : https://prove2.me/theorems/0d23aa21-10b1-50cc-9c3d-fd2cf869136d
-- title:
--   Syracuse 15-step descent, wave 35 chunk 302 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 35 chunk 302 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_bf.hex_af.Def_syracuseSevenMod32New30Step14Wave35Chunk302Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave35_chunk302 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave35Chunk302Classes) :
    syracuseStep^[15] n < n := by sorry
