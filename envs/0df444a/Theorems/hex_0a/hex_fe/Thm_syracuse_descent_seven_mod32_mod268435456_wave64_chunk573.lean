-- Prove2me | Theorems.hex_0a.hex_fe.Thm_syracuse_descent_seven_mod32_mod268435456_wave64_chunk573
-- name    : syracuse_descent_seven_mod32_mod268435456_wave64_chunk573
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T06:33:45.72643+00:00
-- url     : https://prove2.me/theorems/0afef749-f098-5e22-a534-47893d4bc758
-- title:
--   Syracuse 15-step descent, wave 64 chunk 573 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 64 chunk 573 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_41.hex_46.Def_syracuseSevenMod32New32Step18Wave64Chunk573Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave64_chunk573 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave64Chunk573Classes) :
    syracuseStep^[19] n < n := by sorry
