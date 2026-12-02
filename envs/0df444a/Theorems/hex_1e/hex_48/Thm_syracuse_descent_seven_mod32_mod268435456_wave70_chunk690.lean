-- Prove2me | Theorems.hex_1e.hex_48.Thm_syracuse_descent_seven_mod32_mod268435456_wave70_chunk690
-- name    : syracuse_descent_seven_mod32_mod268435456_wave70_chunk690
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T07:37:58.074303+00:00
-- url     : https://prove2.me/theorems/1e4891ed-8ba2-5152-9a5a-fecb6d131808
-- title:
--   Syracuse 15-step descent, wave 70 chunk 690 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 70 chunk 690 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_92.hex_5e.Def_syracuseSevenMod32New32Step18Wave70Chunk690Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave70_chunk690 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave70Chunk690Classes) :
    syracuseStep^[19] n < n := by sorry
