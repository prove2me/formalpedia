-- Prove2me | Theorems.hex_25.hex_44.Thm_ElliottHalberstam_geom_stdAddChar
-- name    : ElliottHalberstam.geom_stdAddChar
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T12:38:53.89815+00:00
-- url     : https://prove2.me/theorems/25443ec2-b299-524a-9ca1-16b7531394cc
-- title:
--   Geometric sum of additive characters
-- statement:
--   For $t \in \mathbb{Z}/P$ with $t \ne 0$ and $K \in \mathbb{N}$,
--   $$\sum_{j=0}^{K} e\Big(-\frac{tj}{P}\Big) = \Big(1 - e\Big(-\frac{t(K+1)}{P}\Big)\Big)\Big(1 - e\Big(-\frac tP\Big)\Big)^{-1},$$
--   where $e(t/P)$ is the standard additive character of $\mathbb{Z}/P$.
--
--   _Role:_ evaluates the kernel in the decoupling identity.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/Decoupling.lean#L92-L102

import Mathlib
import Definitions.hex_b0.hex_db.Def_EH_Decoupling

open Finset
open ElliottHalberstam
variable {P : ℕ} [NeZero P]

theorem ElliottHalberstam.geom_stdAddChar {t : ZMod P} (ht : t ≠ 0) (K : ℕ) :
    ∑ j ∈ range (K + 1), ZMod.stdAddChar (-(t * (j : ZMod P))) =
      (1 - ZMod.stdAddChar (-(t * ((K + 1 : ℕ) : ZMod P)))) *
        (1 - ZMod.stdAddChar (-t) : ℂ)⁻¹ := by sorry
