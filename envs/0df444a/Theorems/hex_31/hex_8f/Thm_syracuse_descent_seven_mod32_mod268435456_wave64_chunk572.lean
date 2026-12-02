-- Prove2me | Theorems.hex_31.hex_8f.Thm_syracuse_descent_seven_mod32_mod268435456_wave64_chunk572
-- name    : syracuse_descent_seven_mod32_mod268435456_wave64_chunk572
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:33:45.282976+00:00
-- url     : https://prove2.me/theorems/318f216e-6585-5ec0-be5e-76a2a741544e
-- title:
--   Syracuse 15-step descent, wave 64 chunk 572 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 64 chunk 572 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_08.hex_8d.Def_syracuseSevenMod32New32Step18Wave64Chunk572Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave64_chunk572 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave64Chunk572Classes) :
    syracuseStep^[19] n < n := by sorry
