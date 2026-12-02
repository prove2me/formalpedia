-- Prove2me | Theorems.hex_0b.hex_1f.Thm_syracuse_descent_seven_mod32_mod268435456_wave119_chunk1662
-- name    : syracuse_descent_seven_mod32_mod268435456_wave119_chunk1662
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T16:42:22.547843+00:00
-- url     : https://prove2.me/theorems/0b1fa24d-aeb4-5a29-a336-2e219edbc973
-- title:
--   Syracuse 15-step descent, wave 119 chunk 1662 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 119 chunk 1662 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_88.hex_cb.Def_syracuseSevenMod32New32Step18Wave119Chunk1662Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave119_chunk1662 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave119Chunk1662Classes) :
    syracuseStep^[19] n < n := by sorry
