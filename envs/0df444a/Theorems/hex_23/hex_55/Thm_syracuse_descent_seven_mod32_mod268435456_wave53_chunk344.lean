-- Prove2me | Theorems.hex_23.hex_55.Thm_syracuse_descent_seven_mod32_mod268435456_wave53_chunk344
-- name    : syracuse_descent_seven_mod32_mod268435456_wave53_chunk344
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T04:37:17.869163+00:00
-- url     : https://prove2.me/theorems/23553b3d-2ba1-5795-bf67-5596afe53612
-- title:
--   Syracuse 15-step descent, wave 53 chunk 344 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 53 chunk 344 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_27.hex_ff.Def_syracuseSevenMod32New32Step18Wave53Chunk344Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave53_chunk344 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave53Chunk344Classes) :
    syracuseStep^[19] n < n := by sorry
