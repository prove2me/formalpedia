-- Prove2me | Theorems.hex_38.hex_2a.Thm_syracuse_descent_seven_mod32_mod268435456_wave57_chunk428
-- name    : syracuse_descent_seven_mod32_mod268435456_wave57_chunk428
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T05:19:16.901262+00:00
-- url     : https://prove2.me/theorems/382a9741-a663-5529-8df3-df5a5a4df4d7
-- title:
--   Syracuse 15-step descent, wave 57 chunk 428 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 57 chunk 428 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_de.hex_d8.Def_syracuseSevenMod32New32Step18Wave57Chunk428Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave57_chunk428 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave57Chunk428Classes) :
    syracuseStep^[19] n < n := by sorry
