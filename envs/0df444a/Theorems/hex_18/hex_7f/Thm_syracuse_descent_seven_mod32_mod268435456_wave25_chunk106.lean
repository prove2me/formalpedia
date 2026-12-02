-- Prove2me | Theorems.hex_18.hex_7f.Thm_syracuse_descent_seven_mod32_mod268435456_wave25_chunk106
-- name    : syracuse_descent_seven_mod32_mod268435456_wave25_chunk106
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:36:21.649075+00:00
-- url     : https://prove2.me/theorems/187f64e3-47a4-55b2-86de-e8bcbc315375
-- title:
--   Syracuse 15-step descent, wave 25 chunk 106 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 25 chunk 106 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_38.hex_2c.Def_syracuseSevenMod32New30Step14Wave25Chunk106Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave25_chunk106 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave25Chunk106Classes) :
    syracuseStep^[15] n < n := by sorry
