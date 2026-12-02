-- Prove2me | Theorems.hex_19.hex_32.Thm_syracuse_descent_seven_mod32_mod268435456_wave85_chunk987
-- name    : syracuse_descent_seven_mod32_mod268435456_wave85_chunk987
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T10:20:13.628082+00:00
-- url     : https://prove2.me/theorems/1932dc10-3617-5f3d-ba2d-396f158b0968
-- title:
--   Syracuse 15-step descent, wave 85 chunk 987 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 85 chunk 987 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_59.hex_7f.Def_syracuseSevenMod32New32Step18Wave85Chunk987Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave85_chunk987 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave85Chunk987Classes) :
    syracuseStep^[19] n < n := by sorry
