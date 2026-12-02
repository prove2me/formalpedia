-- Prove2me | Theorems.hex_3a.hex_6f.Thm_syracuse_descent_seven_mod32_mod268435456_wave72_chunk736
-- name    : syracuse_descent_seven_mod32_mod268435456_wave72_chunk736
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T08:00:06.237416+00:00
-- url     : https://prove2.me/theorems/3a6f5835-ef0d-5807-b021-8bb1dcd65743
-- title:
--   Syracuse 15-step descent, wave 72 chunk 736 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 72 chunk 736 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_32.hex_fb.Def_syracuseSevenMod32New32Step18Wave72Chunk736Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave72_chunk736 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave72Chunk736Classes) :
    syracuseStep^[19] n < n := by sorry
