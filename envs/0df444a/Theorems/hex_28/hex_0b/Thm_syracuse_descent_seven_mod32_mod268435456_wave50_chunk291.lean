-- Prove2me | Theorems.hex_28.hex_0b.Thm_syracuse_descent_seven_mod32_mod268435456_wave50_chunk291
-- name    : syracuse_descent_seven_mod32_mod268435456_wave50_chunk291
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:03:51.08505+00:00
-- url     : https://prove2.me/theorems/280bd49e-2f5b-5646-b804-42440fafcded
-- title:
--   Syracuse 15-step descent, wave 50 chunk 291 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 50 chunk 291 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_82.hex_41.Def_syracuseSevenMod32New32Step18Wave50Chunk291Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave50_chunk291 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave50Chunk291Classes) :
    syracuseStep^[19] n < n := by sorry
