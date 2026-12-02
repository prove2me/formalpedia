-- Prove2me | Theorems.hex_40.hex_47.Thm_syracuse_descent_seven_mod32_mod268435456_wave109_chunk1469
-- name    : syracuse_descent_seven_mod32_mod268435456_wave109_chunk1469
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T14:48:39.242343+00:00
-- url     : https://prove2.me/theorems/4047ad5c-61cf-51f3-b204-b164a1c934a4
-- title:
--   Syracuse 15-step descent, wave 109 chunk 1469 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 109 chunk 1469 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_fb.hex_6f.Def_syracuseSevenMod32New32Step18Wave109Chunk1469Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave109_chunk1469 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave109Chunk1469Classes) :
    syracuseStep^[19] n < n := by sorry
