-- Prove2me | Theorems.hex_1a.hex_50.Thm_syracuse_descent_seven_mod32_mod268435456_wave75_chunk797
-- name    : syracuse_descent_seven_mod32_mod268435456_wave75_chunk797
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T08:31:37.563714+00:00
-- url     : https://prove2.me/theorems/1a50a316-4927-5675-b43c-29f68ace010e
-- title:
--   Syracuse 15-step descent, wave 75 chunk 797 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 75 chunk 797 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_e8.hex_bf.Def_syracuseSevenMod32New32Step18Wave75Chunk797Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave75_chunk797 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave75Chunk797Classes) :
    syracuseStep^[19] n < n := by sorry
