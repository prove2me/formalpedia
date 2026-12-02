-- Prove2me | Theorems.hex_07.hex_81.Thm_syracuse_descent_seven_mod32_mod268435456_wave32_chunk249
-- name    : syracuse_descent_seven_mod32_mod268435456_wave32_chunk249
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T00:48:54.933266+00:00
-- url     : https://prove2.me/theorems/0781cba0-dc91-5c92-9a89-597189cd10de
-- title:
--   Syracuse 15-step descent, wave 32 chunk 249 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 32 chunk 249 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_9f.hex_14.Def_syracuseSevenMod32New30Step14Wave32Chunk249Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave32_chunk249 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave32Chunk249Classes) :
    syracuseStep^[15] n < n := by sorry
