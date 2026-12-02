-- Prove2me | Theorems.hex_2a.hex_80.Thm_syracuse_descent_seven_mod32_mod268435456_wave83_chunk949
-- name    : syracuse_descent_seven_mod32_mod268435456_wave83_chunk949
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:59:00.01454+00:00
-- url     : https://prove2.me/theorems/2a807760-7061-56ae-bd50-c6a4ee5d7e2f
-- title:
--   Syracuse 15-step descent, wave 83 chunk 949 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 83 chunk 949 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_e0.hex_55.Def_syracuseSevenMod32New32Step18Wave83Chunk949Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave83_chunk949 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave83Chunk949Classes) :
    syracuseStep^[19] n < n := by sorry
