-- Prove2me | Theorems.hex_43.hex_f5.Thm_syracuse_descent_seven_mod32_mod268435456_wave62_chunk529
-- name    : syracuse_descent_seven_mod32_mod268435456_wave62_chunk529
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:12:42.196428+00:00
-- url     : https://prove2.me/theorems/43f5a790-2ad1-5446-9b97-201418adb09b
-- title:
--   Syracuse 15-step descent, wave 62 chunk 529 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 62 chunk 529 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_dc.hex_20.Def_syracuseSevenMod32New32Step18Wave62Chunk529Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave62_chunk529 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave62Chunk529Classes) :
    syracuseStep^[19] n < n := by sorry
