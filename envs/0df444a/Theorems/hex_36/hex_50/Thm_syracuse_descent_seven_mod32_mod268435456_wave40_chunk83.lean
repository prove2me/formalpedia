-- Prove2me | Theorems.hex_36.hex_50.Thm_syracuse_descent_seven_mod32_mod268435456_wave40_chunk83
-- name    : syracuse_descent_seven_mod32_mod268435456_wave40_chunk83
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T02:19:45.055801+00:00
-- url     : https://prove2.me/theorems/36502aeb-8519-5790-9ce3-452f5cf24bb1
-- title:
--   Syracuse 15-step descent, wave 40 chunk 83 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 40 chunk 83 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_88.hex_e9.Def_syracuseSevenMod32New32Step18Wave40Chunk83Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave40_chunk83 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave40Chunk83Classes) :
    syracuseStep^[19] n < n := by sorry
