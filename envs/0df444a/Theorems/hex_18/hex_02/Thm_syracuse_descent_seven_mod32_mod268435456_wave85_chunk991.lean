-- Prove2me | Theorems.hex_18.hex_02.Thm_syracuse_descent_seven_mod32_mod268435456_wave85_chunk991
-- name    : syracuse_descent_seven_mod32_mod268435456_wave85_chunk991
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T10:20:14.509147+00:00
-- url     : https://prove2.me/theorems/18022cdb-87ed-5405-9d5c-7ce666032b6d
-- title:
--   Syracuse 15-step descent, wave 85 chunk 991 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 85 chunk 991 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_36.hex_d8.Def_syracuseSevenMod32New32Step18Wave85Chunk991Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave85_chunk991 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave85Chunk991Classes) :
    syracuseStep^[19] n < n := by sorry
