-- Prove2me | Theorems.hex_04.hex_48.Thm_syracuse_descent_seven_mod32_mod268435456_wave80_chunk887
-- name    : syracuse_descent_seven_mod32_mod268435456_wave80_chunk887
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:25:00.493043+00:00
-- url     : https://prove2.me/theorems/04484eb4-92bb-53b5-a588-d3b431ad8f17
-- title:
--   Syracuse 15-step descent, wave 80 chunk 887 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 80 chunk 887 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_c3.hex_44.Def_syracuseSevenMod32New32Step18Wave80Chunk887Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave80_chunk887 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave80Chunk887Classes) :
    syracuseStep^[19] n < n := by sorry
