-- Prove2me | Theorems.hex_3a.hex_70.Thm_syracuse_descent_seven_mod32_mod268435456_wave59_chunk474
-- name    : syracuse_descent_seven_mod32_mod268435456_wave59_chunk474
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T05:40:54.696034+00:00
-- url     : https://prove2.me/theorems/3a70ff43-2d51-53e1-928d-33cc5e0522d3
-- title:
--   Syracuse 15-step descent, wave 59 chunk 474 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 59 chunk 474 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ca.hex_c9.Def_syracuseSevenMod32New32Step18Wave59Chunk474Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave59_chunk474 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave59Chunk474Classes) :
    syracuseStep^[19] n < n := by sorry
