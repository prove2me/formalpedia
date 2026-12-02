-- Prove2me | Theorems.hex_17.hex_e3.Thm_syracuse_descent_seven_mod32_mod268435456_wave87_chunk1026
-- name    : syracuse_descent_seven_mod32_mod268435456_wave87_chunk1026
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T10:43:01.247934+00:00
-- url     : https://prove2.me/theorems/17e35c7e-2df2-569d-9264-6881fcc3bf2e
-- title:
--   Syracuse 15-step descent, wave 87 chunk 1026 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 87 chunk 1026 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_0e.hex_d3.Def_syracuseSevenMod32New32Step18Wave87Chunk1026Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave87_chunk1026 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave87Chunk1026Classes) :
    syracuseStep^[19] n < n := by sorry
