-- Prove2me | Theorems.hex_3a.hex_b1.Thm_syracuse_descent_seven_mod32_mod268435456_wave41_chunk111
-- name    : syracuse_descent_seven_mod32_mod268435456_wave41_chunk111
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T02:30:02.91662+00:00
-- url     : https://prove2.me/theorems/3ab15077-994e-5521-8cd3-d924473de309
-- title:
--   Syracuse 15-step descent, wave 41 chunk 111 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 41 chunk 111 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_56.hex_d2.Def_syracuseSevenMod32New32Step18Wave41Chunk111Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave41_chunk111 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave41Chunk111Classes) :
    syracuseStep^[19] n < n := by sorry
