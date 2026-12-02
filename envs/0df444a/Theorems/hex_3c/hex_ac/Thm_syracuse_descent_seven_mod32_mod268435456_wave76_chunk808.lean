-- Prove2me | Theorems.hex_3c.hex_ac.Thm_syracuse_descent_seven_mod32_mod268435456_wave76_chunk808
-- name    : syracuse_descent_seven_mod32_mod268435456_wave76_chunk808
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T08:42:07.317157+00:00
-- url     : https://prove2.me/theorems/3cac8898-6719-5097-b07e-a84d6a5aed2b
-- title:
--   Syracuse 15-step descent, wave 76 chunk 808 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 76 chunk 808 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_ee.hex_ab.Def_syracuseSevenMod32New32Step18Wave76Chunk808Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave76_chunk808 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave76Chunk808Classes) :
    syracuseStep^[19] n < n := by sorry
