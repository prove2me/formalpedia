-- Prove2me | Theorems.hex_28.hex_4b.Thm_syracuse_descent_seven_mod32_mod268435456_wave11_chunk34
-- name    : syracuse_descent_seven_mod32_mod268435456_wave11_chunk34
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-01T20:57:16.678645+00:00
-- url     : https://prove2.me/theorems/284b352d-bbc8-5609-9d53-62347285a8c1
-- title:
--   Syracuse 15-step descent, wave 11 chunk 34 modulo $2^{28}$
-- statement:
--   For every natural $n$ with $n \bmod 2^{28}$ in wave 11 chunk 34 of the certified residue list, the fifteenth Syracuse iterate of $n$ is strictly smaller than $n$.

import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Definitions.hex_9a.hex_bf.Def_syracuseSevenMod32New28Step16Wave11Chunk34Classes
import Mathlib.Logic.Function.Iterate
set_option autoImplicit false
set_option maxRecDepth 200000

theorem syracuse_descent_seven_mod32_mod268435456_wave11_chunk34 (n : ℕ)
    (h : n % 268435456 ∈ syracuseSevenMod32New28Step16Wave11Chunk34Classes) :
    syracuseStep^[17] n < n := by sorry
