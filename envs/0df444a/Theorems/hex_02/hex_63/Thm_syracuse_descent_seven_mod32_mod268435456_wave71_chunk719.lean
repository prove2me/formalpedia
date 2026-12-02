-- Prove2me | Theorems.hex_02.hex_63.Thm_syracuse_descent_seven_mod32_mod268435456_wave71_chunk719
-- name    : syracuse_descent_seven_mod32_mod268435456_wave71_chunk719
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T07:49:31.613066+00:00
-- url     : https://prove2.me/theorems/02630371-a14c-57eb-adb6-840b4c8695d7
-- title:
--   Syracuse 15-step descent, wave 71 chunk 719 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 71 chunk 719 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_f8.hex_77.Def_syracuseSevenMod32New32Step18Wave71Chunk719Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave71_chunk719 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave71Chunk719Classes) :
    syracuseStep^[19] n < n := by sorry
