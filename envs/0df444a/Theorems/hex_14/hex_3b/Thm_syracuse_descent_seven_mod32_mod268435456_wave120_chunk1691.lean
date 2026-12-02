-- Prove2me | Theorems.hex_14.hex_3b.Thm_syracuse_descent_seven_mod32_mod268435456_wave120_chunk1691
-- name    : syracuse_descent_seven_mod32_mod268435456_wave120_chunk1691
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T16:53:34.696132+00:00
-- url     : https://prove2.me/theorems/143b7697-5a29-53d7-8a99-5ef44d386dd0
-- title:
--   Syracuse 15-step descent, wave 120 chunk 1691 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 120 chunk 1691 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_90.hex_6f.Def_syracuseSevenMod32New32Step18Wave120Chunk1691Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave120_chunk1691 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave120Chunk1691Classes) :
    syracuseStep^[19] n < n := by sorry
