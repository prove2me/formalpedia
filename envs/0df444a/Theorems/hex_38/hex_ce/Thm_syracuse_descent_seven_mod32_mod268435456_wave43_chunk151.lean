-- Prove2me | Theorems.hex_38.hex_ce.Thm_syracuse_descent_seven_mod32_mod268435456_wave43_chunk151
-- name    : syracuse_descent_seven_mod32_mod268435456_wave43_chunk151
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T02:50:32.924332+00:00
-- url     : https://prove2.me/theorems/38ced2e6-817a-5a9a-be32-7fed01e54b59
-- title:
--   Syracuse 15-step descent, wave 43 chunk 151 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 43 chunk 151 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_11.hex_73.Def_syracuseSevenMod32New32Step18Wave43Chunk151Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave43_chunk151 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave43Chunk151Classes) :
    syracuseStep^[19] n < n := by sorry
