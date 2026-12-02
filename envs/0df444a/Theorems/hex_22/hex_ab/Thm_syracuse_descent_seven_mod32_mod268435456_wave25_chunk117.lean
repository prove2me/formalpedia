-- Prove2me | Theorems.hex_22.hex_ab.Thm_syracuse_descent_seven_mod32_mod268435456_wave25_chunk117
-- name    : syracuse_descent_seven_mod32_mod268435456_wave25_chunk117
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:36:22.553074+00:00
-- url     : https://prove2.me/theorems/22ab8818-4c03-5718-aa87-003674bbdc20
-- title:
--   Syracuse 15-step descent, wave 25 chunk 117 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 25 chunk 117 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_65.hex_fe.Def_syracuseSevenMod32New30Step14Wave25Chunk117Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave25_chunk117 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave25Chunk117Classes) :
    syracuseStep^[15] n < n := by sorry
