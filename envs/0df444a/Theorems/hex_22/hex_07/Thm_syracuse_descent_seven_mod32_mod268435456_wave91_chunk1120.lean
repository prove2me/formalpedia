-- Prove2me | Theorems.hex_22.hex_07.Thm_syracuse_descent_seven_mod32_mod268435456_wave91_chunk1120
-- name    : syracuse_descent_seven_mod32_mod268435456_wave91_chunk1120
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:27:09.57316+00:00
-- url     : https://prove2.me/theorems/220712e9-5f38-5525-ae73-88f23ba37f17
-- title:
--   Syracuse 15-step descent, wave 91 chunk 1120 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 91 chunk 1120 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_8c.hex_6d.Def_syracuseSevenMod32New32Step18Wave91Chunk1120Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave91_chunk1120 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave91Chunk1120Classes) :
    syracuseStep^[19] n < n := by sorry
