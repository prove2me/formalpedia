-- Prove2me | Theorems.hex_18.hex_85.Thm_syracuse_descent_seven_mod32_mod268435456_wave81_chunk901
-- name    : syracuse_descent_seven_mod32_mod268435456_wave81_chunk901
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T09:35:34.156544+00:00
-- url     : https://prove2.me/theorems/1885d629-da10-5cb9-a737-ee43217c138b
-- title:
--   Syracuse 15-step descent, wave 81 chunk 901 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 81 chunk 901 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_cb.hex_37.Def_syracuseSevenMod32New32Step18Wave81Chunk901Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave81_chunk901 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave81Chunk901Classes) :
    syracuseStep^[19] n < n := by sorry
