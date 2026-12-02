-- Prove2me | Theorems.hex_01.hex_51.Thm_syracuse_descent_seven_mod32_mod268435456_wave26_chunk126
-- name    : syracuse_descent_seven_mod32_mod268435456_wave26_chunk126
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T23:46:36.553481+00:00
-- url     : https://prove2.me/theorems/015107a3-796b-5dab-9be0-4961d741795e
-- title:
--   Syracuse 15-step descent, wave 26 chunk 126 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 26 chunk 126 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_6f.hex_5b.Def_syracuseSevenMod32New30Step14Wave26Chunk126Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave26_chunk126 (n : ℕ)
    (h : n % 1073741824 ∈ syracuseSevenMod32New30Step14Wave26Chunk126Classes) :
    syracuseStep^[15] n < n := by sorry
