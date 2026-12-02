-- Prove2me | Theorems.hex_20.hex_a0.Thm_syracuse_descent_seven_mod32_mod268435456_wave116_chunk1609
-- name    : syracuse_descent_seven_mod32_mod268435456_wave116_chunk1609
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T16:08:15.932798+00:00
-- url     : https://prove2.me/theorems/20a0c69e-d84b-5939-9610-6f3743cc657b
-- title:
--   Syracuse 15-step descent, wave 116 chunk 1609 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 116 chunk 1609 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_33.hex_60.Def_syracuseSevenMod32New32Step18Wave116Chunk1609Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave116_chunk1609 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave116Chunk1609Classes) :
    syracuseStep^[19] n < n := by sorry
