-- Prove2me | Theorems.hex_1d.hex_35.Thm_syracuse_descent_seven_mod32_mod268435456_wave97_chunk1221
-- name    : syracuse_descent_seven_mod32_mod268435456_wave97_chunk1221
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T12:33:23.777966+00:00
-- url     : https://prove2.me/theorems/1d354ca9-40cf-5088-86f0-d21639f17fdd
-- title:
--   Syracuse 15-step descent, wave 97 chunk 1221 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 97 chunk 1221 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_11.hex_fe.Def_syracuseSevenMod32New32Step18Wave97Chunk1221Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave97_chunk1221 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave97Chunk1221Classes) :
    syracuseStep^[19] n < n := by sorry
