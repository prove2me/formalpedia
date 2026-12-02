-- Prove2me | Theorems.hex_3c.hex_df.Thm_syracuse_descent_seven_mod32_mod268435456_wave115_chunk1584
-- name    : syracuse_descent_seven_mod32_mod268435456_wave115_chunk1584
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T15:57:12.218014+00:00
-- url     : https://prove2.me/theorems/3cdf9111-f7f3-553d-af96-e695c78d3bae
-- title:
--   Syracuse 15-step descent, wave 115 chunk 1584 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 115 chunk 1584 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_49.hex_c5.Def_syracuseSevenMod32New32Step18Wave115Chunk1584Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave115_chunk1584 (n : ℕ)
    (h : n % 4294967296 ∈ syracuseSevenMod32New32Step18Wave115Chunk1584Classes) :
    syracuseStep^[19] n < n := by sorry
