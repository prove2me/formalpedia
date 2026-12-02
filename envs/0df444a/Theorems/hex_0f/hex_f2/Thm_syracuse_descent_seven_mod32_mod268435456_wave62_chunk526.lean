-- Prove2me | Theorems.hex_0f.hex_f2.Thm_syracuse_descent_seven_mod32_mod268435456_wave62_chunk526
-- name    : syracuse_descent_seven_mod32_mod268435456_wave62_chunk526
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:12:44.608731+00:00
-- url     : https://prove2.me/theorems/0ff2e066-4b16-4d62-9645-3db330204b93
-- title:
--   Syracuse 15-step descent, wave 62 chunk 526 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 62 chunk 526 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_17.hex_d1.Def_syracuseSevenMod32New32Step18Wave62Chunk526Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave62_chunk526 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave62Chunk526Classes) :
    syracuseStep^[19] n < n := by sorry
