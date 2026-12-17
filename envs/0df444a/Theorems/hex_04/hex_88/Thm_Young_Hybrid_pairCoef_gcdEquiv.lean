-- Prove2me | Theorems.hex_04.hex_88.Thm_Young_Hybrid_pairCoef_gcdEquiv
-- name    : Young.Hybrid.pairCoef_gcdEquiv
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:21:48.69874+00:00
-- url     : https://prove2.me/theorems/0488f263-8d29-54bb-aab9-81d9162a04cf
-- title:
--   The term of the double series at (g a, g b) factors
-- statement:
--   The term of the double series at $(g a, g b)$ factors.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `DualSum`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/DualSum.lean#L71-L92

import Definitions.hex_d8.hex_6e.Def_Young_Hybrid_DualSum
import Definitions.hex_64.hex_88.Def_Young_Hybrid_ElemMellin
import Definitions.hex_31.hex_e1.Def_Young_Hybrid_FEPair
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Definitions.hex_9d.hex_4e.Def_Young_Hybrid_GaussWeight
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_e5.hex_2e.Def_Young_Hybrid_LFunGrowth
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

open Complex
open Young
open Young.Hybrid

theorem Young.Hybrid.pairCoef_gcdEquiv {M : ℕ} [NeZero M] (χ : DirichletCharacter ℂ M) (u : ℝ) (w : ℂ)
    (g : ℕ) (c : CopPair) :
    pairCoef χ u (gcdEquiv (g, c)) *
        ((((gcdEquiv (g, c)).1 + 1) * ((gcdEquiv (g, c)).2 + 1) : ℕ) : ℂ) ^ (-w) =
      (copInd M g * (((g + 1) * (g + 1) : ℕ) : ℂ) ^ (-w)) *
        (pairCoef χ u c.1 * (((c.1.1 + 1) * (c.1.2 + 1) : ℕ) : ℂ) ^ (-w)) := by sorry
