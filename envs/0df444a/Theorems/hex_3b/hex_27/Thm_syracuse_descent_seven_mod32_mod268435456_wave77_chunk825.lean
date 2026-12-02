-- Prove2me | Theorems.hex_3b.hex_27.Thm_syracuse_descent_seven_mod32_mod268435456_wave77_chunk825
-- name    : syracuse_descent_seven_mod32_mod268435456_wave77_chunk825
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T08:52:32.4058+00:00
-- url     : https://prove2.me/theorems/3b2731a1-5f64-5cc5-b44f-b3d9a1efbbcb
-- title:
--   Syracuse 15-step descent, wave 77 chunk 825 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 77 chunk 825 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_cd.hex_30.Def_syracuseSevenMod32New32Step18Wave77Chunk825Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave77_chunk825 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave77Chunk825Classes) :
    syracuseStep^[19] n < n := by sorry
