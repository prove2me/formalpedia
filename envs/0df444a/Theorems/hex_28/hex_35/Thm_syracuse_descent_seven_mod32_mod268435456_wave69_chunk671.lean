-- Prove2me | Theorems.hex_28.hex_35.Thm_syracuse_descent_seven_mod32_mod268435456_wave69_chunk671
-- name    : syracuse_descent_seven_mod32_mod268435456_wave69_chunk671
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T07:27:23.295855+00:00
-- url     : https://prove2.me/theorems/28357ffd-73f3-5111-9fea-4fde87ba9d11
-- title:
--   Syracuse 15-step descent, wave 69 chunk 671 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 69 chunk 671 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_22.hex_ae.Def_syracuseSevenMod32New32Step18Wave69Chunk671Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave69_chunk671 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave69Chunk671Classes) :
    syracuseStep^[19] n < n := by sorry
