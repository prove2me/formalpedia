-- Prove2me | Theorems.hex_35.hex_73.Thm_syracuse_descent_seven_mod32_mod268435456_wave70_chunk684
-- name    : syracuse_descent_seven_mod32_mod268435456_wave70_chunk684
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T07:37:58.202508+00:00
-- url     : https://prove2.me/theorems/35732516-1ae4-5f59-ad74-39e5c2fd97ec
-- title:
--   Syracuse 15-step descent, wave 70 chunk 684 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 70 chunk 684 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_91.hex_e3.Def_syracuseSevenMod32New32Step18Wave70Chunk684Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave70_chunk684 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave70Chunk684Classes) :
    syracuseStep^[19] n < n := by sorry
