-- Prove2me | Theorems.hex_3a.hex_05.Thm_syracuse_descent_seven_mod32_mod268435456_wave39_chunk69
-- name    : syracuse_descent_seven_mod32_mod268435456_wave39_chunk69
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T02:08:50.846827+00:00
-- url     : https://prove2.me/theorems/3a051ba5-d2d0-524a-a7dd-51e26fb2d252
-- title:
--   Syracuse 15-step descent, wave 39 chunk 69 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 39 chunk 69 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_de.hex_4e.Def_syracuseSevenMod32New32Step18Wave39Chunk69Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave39_chunk69 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave39Chunk69Classes) :
    syracuseStep^[19] n < n := by sorry
