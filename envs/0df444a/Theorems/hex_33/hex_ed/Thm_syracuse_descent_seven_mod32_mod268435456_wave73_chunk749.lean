-- Prove2me | Theorems.hex_33.hex_ed.Thm_syracuse_descent_seven_mod32_mod268435456_wave73_chunk749
-- name    : syracuse_descent_seven_mod32_mod268435456_wave73_chunk749
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T08:10:38.971751+00:00
-- url     : https://prove2.me/theorems/33ed24f8-622d-55e5-9e6c-8e903300ad2b
-- title:
--   Syracuse 15-step descent, wave 73 chunk 749 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 73 chunk 749 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_d1.hex_0d.Def_syracuseSevenMod32New32Step18Wave73Chunk749Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave73_chunk749 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave73Chunk749Classes) :
    syracuseStep^[19] n < n := by sorry
