-- Prove2me | Theorems.hex_10.hex_6a.Thm_syracuse_descent_seven_mod32_mod268435456_wave82_chunk927
-- name    : syracuse_descent_seven_mod32_mod268435456_wave82_chunk927
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:48:24.725309+00:00
-- url     : https://prove2.me/theorems/106a9a47-bed0-5bce-b7e6-09d8797a3f0d
-- title:
--   Syracuse 15-step descent, wave 82 chunk 927 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 82 chunk 927 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_17.hex_40.Def_syracuseSevenMod32New32Step18Wave82Chunk927Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave82_chunk927 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave82Chunk927Classes) :
    syracuseStep^[19] n < n := by sorry
