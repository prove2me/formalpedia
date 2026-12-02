-- Prove2me | Theorems.hex_3b.hex_55.Thm_syracuse_descent_seven_mod32_mod268435456_wave30_chunk210
-- name    : syracuse_descent_seven_mod32_mod268435456_wave30_chunk210
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T00:27:23.557043+00:00
-- url     : https://prove2.me/theorems/3b556043-396b-59c7-b161-2cd82e2643b5
-- title:
--   Syracuse 15-step descent, wave 30 chunk 210 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 30 chunk 210 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_18.hex_f3.Def_syracuseSevenMod32New30Step14Wave30Chunk210Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave30_chunk210 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave30Chunk210Classes) :
    syracuseStep^[15] n < n := by sorry
