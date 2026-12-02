-- Prove2me | Theorems.hex_2a.hex_8a.Thm_syracuse_descent_seven_mod32_mod268435456_wave24_chunk96
-- name    : syracuse_descent_seven_mod32_mod268435456_wave24_chunk96
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:26:35.533997+00:00
-- url     : https://prove2.me/theorems/2a8aa99e-441f-56d9-b26e-98ffaee97043
-- title:
--   Syracuse 15-step descent, wave 24 chunk 96 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 24 chunk 96 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_53.hex_75.Def_syracuseSevenMod32New30Step14Wave24Chunk96Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave24_chunk96 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave24Chunk96Classes) :
    syracuseStep^[15] n < n := by sorry
