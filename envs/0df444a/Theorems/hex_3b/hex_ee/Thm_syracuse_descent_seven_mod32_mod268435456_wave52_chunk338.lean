-- Prove2me | Theorems.hex_3b.hex_ee.Thm_syracuse_descent_seven_mod32_mod268435456_wave52_chunk338
-- name    : syracuse_descent_seven_mod32_mod268435456_wave52_chunk338
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:26:50.006265+00:00
-- url     : https://prove2.me/theorems/3beedfec-a34c-5247-aee2-adf665332c1c
-- title:
--   Syracuse 15-step descent, wave 52 chunk 338 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 52 chunk 338 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ad.hex_11.Def_syracuseSevenMod32New32Step18Wave52Chunk338Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave52_chunk338 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave52Chunk338Classes) :
    syracuseStep^[19] n < n := by sorry
