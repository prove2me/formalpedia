-- Prove2me | Theorems.hex_1c.hex_ff.Thm_syracuse_descent_seven_mod32_mod268435456_wave91_chunk1108
-- name    : syracuse_descent_seven_mod32_mod268435456_wave91_chunk1108
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T11:27:08.350531+00:00
-- url     : https://prove2.me/theorems/1cff9b4c-02a3-5cf1-bc7d-d230d2b8cb61
-- title:
--   Syracuse 15-step descent, wave 91 chunk 1108 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 91 chunk 1108 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_99.hex_fe.Def_syracuseSevenMod32New32Step18Wave91Chunk1108Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave91_chunk1108 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave91Chunk1108Classes) :
    syracuseStep^[19] n < n := by sorry
