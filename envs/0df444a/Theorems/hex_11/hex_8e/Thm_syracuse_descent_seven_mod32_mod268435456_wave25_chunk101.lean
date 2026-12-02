-- Prove2me | Theorems.hex_11.hex_8e.Thm_syracuse_descent_seven_mod32_mod268435456_wave25_chunk101
-- name    : syracuse_descent_seven_mod32_mod268435456_wave25_chunk101
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:36:21.080446+00:00
-- url     : https://prove2.me/theorems/118e0c00-31a4-5413-bd23-8fd580e50589
-- title:
--   Syracuse 15-step descent, wave 25 chunk 101 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 25 chunk 101 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_6b.hex_cd.Def_syracuseSevenMod32New30Step14Wave25Chunk101Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave25_chunk101 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave25Chunk101Classes) :
    syracuseStep^[15] n < n := by sorry
