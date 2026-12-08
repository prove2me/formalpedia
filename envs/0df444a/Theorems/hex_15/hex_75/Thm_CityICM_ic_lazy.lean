-- Prove2me | Theorems.hex_15.hex_75.Thm_CityICM_ic_lazy
-- name    : CityICM.ic_lazy
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:41:11.167922+00:00
-- url     : https://prove2.me/theorems/1575a2dc-bc93-5b66-9e58-6b2313d9a98b
-- title:
--   Lazy sampling of the ideal cipher with forward and inverse queries
-- statement:
--   Let $K,B$ be finite, $c$ an oracle algorithm with forward and inverse access to a cipher $E:K\to\mathrm{Perm}(B)$, and $\varphi$ a real-valued function of its output. The average of $\varphi(c^{E,E^{-1}})$ over a uniformly random cipher equals its expectation under lazy sampling from the empty table: a repeated query is answered from the table; a fresh forward query $(k,x)$ is answered by $y$ uniform over the blocks that are not yet an output under key $k$; a fresh inverse query $(k,y)$ by $x$ uniform over the blocks that are not yet an input under $k$. The equality is exact.
-- source:
--   Folklore; the first step of the ideal-cipher proofs in J. Black, P. Rogaway, T. Shrimpton, Black-Box Analysis of the Block-Cipher-Based Hash-Function Constructions from PGV, CRYPTO 2002, https://eprint.iacr.org/2002/066

import Mathlib
import Definitions.hex_45.hex_0b.Def_CityICM

namespace CityICM

/-- **Lazy sampling of the ideal cipher.** For every oracle computation `c` with forward
and inverse access to a cipher and every real-valued function `φ` of its output, the
average of `φ` over a uniformly random cipher `E : K → Equiv.Perm B` equals the
expectation under lazy sampling from the empty table: each fresh forward answer is
uniform over the blocks not yet used as outputs under that key, each fresh inverse answer
uniform over the blocks not yet used as inputs under that key. -/
theorem ic_lazy {K B α : Type} [Fintype K] [DecidableEq K] [Fintype B] [DecidableEq B]
    (c : OComp (Query K B) B α) (φ : α → ℝ) :
    (∑ E : Cipher K B, φ (c.eval (icO E))) / (Fintype.card (Cipher K B) : ℝ) =
      lazyExp φ c [] := by
  sorry

end CityICM
