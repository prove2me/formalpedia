-- Prove2me | Theorems.hex_3d.hex_df.Thm_syracuse_descent_seven_mod32_mod268435456_wave32_chunk253
-- name    : syracuse_descent_seven_mod32_mod268435456_wave32_chunk253
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T00:48:55.966183+00:00
-- url     : https://prove2.me/theorems/3ddffc38-c8d9-53be-8b8e-586c61763c86
-- title:
--   Syracuse 15-step descent, wave 32 chunk 253 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 32 chunk 253 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_e9.hex_6b.Def_syracuseSevenMod32New30Step14Wave32Chunk253Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave32_chunk253 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave32Chunk253Classes) :
    syracuseStep^[15] n < n := by sorry
