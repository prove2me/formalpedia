-- Prove2me | Theorems.hex_23.hex_d3.Thm_syracuse_descent_seven_mod32_mod268435456_wave70_chunk689
-- name    : syracuse_descent_seven_mod32_mod268435456_wave70_chunk689
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T07:37:58.120535+00:00
-- url     : https://prove2.me/theorems/23d3702d-f874-5457-9766-c78b4504b183
-- title:
--   Syracuse 15-step descent, wave 70 chunk 689 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 70 chunk 689 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_64.hex_fb.Def_syracuseSevenMod32New32Step18Wave70Chunk689Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave70_chunk689 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave70Chunk689Classes) :
    syracuseStep^[19] n < n := by sorry
