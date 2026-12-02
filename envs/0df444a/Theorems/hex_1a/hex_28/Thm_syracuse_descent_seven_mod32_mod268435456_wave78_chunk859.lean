-- Prove2me | Theorems.hex_1a.hex_28.Thm_syracuse_descent_seven_mod32_mod268435456_wave78_chunk859
-- name    : syracuse_descent_seven_mod32_mod268435456_wave78_chunk859
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:03:14.582517+00:00
-- url     : https://prove2.me/theorems/1a28e8f7-a256-5208-b1ee-18aa39cc16a6
-- title:
--   Syracuse 15-step descent, wave 78 chunk 859 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 78 chunk 859 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_9d.hex_43.Def_syracuseSevenMod32New32Step18Wave78Chunk859Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave78_chunk859 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave78Chunk859Classes) :
    syracuseStep^[19] n < n := by sorry
