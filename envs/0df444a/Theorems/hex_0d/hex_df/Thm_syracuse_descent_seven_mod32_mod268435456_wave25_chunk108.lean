-- Prove2me | Theorems.hex_0d.hex_df.Thm_syracuse_descent_seven_mod32_mod268435456_wave25_chunk108
-- name    : syracuse_descent_seven_mod32_mod268435456_wave25_chunk108
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:36:21.669008+00:00
-- url     : https://prove2.me/theorems/0ddf448c-5406-5b83-be16-4f5dff958893
-- title:
--   Syracuse 15-step descent, wave 25 chunk 108 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 25 chunk 108 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_9d.hex_90.Def_syracuseSevenMod32New30Step14Wave25Chunk108Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave25_chunk108 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave25Chunk108Classes) :
    syracuseStep^[15] n < n := by sorry
