-- Prove2me | Theorems.hex_35.hex_3f.Thm_syracuse_descent_seven_mod32_mod268435456_wave71_chunk705
-- name    : syracuse_descent_seven_mod32_mod268435456_wave71_chunk705
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T07:49:29.90399+00:00
-- url     : https://prove2.me/theorems/353fd6f3-e1e0-5407-823e-13dcbc01464f
-- title:
--   Syracuse 15-step descent, wave 71 chunk 705 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 71 chunk 705 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_e4.hex_59.Def_syracuseSevenMod32New32Step18Wave71Chunk705Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave71_chunk705 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave71Chunk705Classes) :
    syracuseStep^[19] n < n := by sorry
