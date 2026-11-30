-- Prove2me | Theorems.hex_26.hex_69.Thm_SetCoverThreshold_MaxCover_MCT_mcRaw_n
-- name    : SetCoverThreshold.MaxCover.MCT.mcRaw_n
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:56:25.711125+00:00
-- url     : https://prove2.me/theorems/2669f1e4-ec1d-4ee1-aff0-22289a4c5057
-- title:
--   Number of points of the explicit instance
-- statement:
--   For every raw CNF formula with $M$ clauses and all $\ell,k$, the explicit instance `mcRaw` has
--
--   $$N=(3M)^{\ell}\,k^{2^\ell}$$
--
--   points: one copy of the explicit partition system $\{0,\dots,k-1\}^{2^\ell}$ (with $m=k^{L}$, $L=2^\ell$ points) for each of the $(3M)^\ell$ random strings.
-- source:
--   Feige 1998, A threshold of ln n for approximating set cover, J. ACM 45(4) 634–652, https://doi.org/10.1145/285055.285059, p. 649, proof of Theorem 5.3 (the reduction is polynomial for constant k and ℓ)

import Mathlib
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs
import Definitions.hex_9d.hex_14.Def_SetCoverThreshold_MaxCover_Explicit

namespace SetCoverThreshold.MaxCover.MCT

theorem mcRaw_n (cl : List (List (Bool × ℕ))) (ℓ k : ℕ) (tab : List (List Bool)) :
    (mcRaw cl ℓ k tab).n = (3 * cl.length) ^ ℓ * k ^ 2 ^ ℓ := by sorry

end SetCoverThreshold.MaxCover.MCT
