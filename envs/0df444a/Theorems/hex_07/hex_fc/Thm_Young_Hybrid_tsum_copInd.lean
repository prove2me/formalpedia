-- Prove2me | Theorems.hex_07.hex_fc.Thm_Young_Hybrid_tsum_copInd
-- name    : Young.Hybrid.tsum_copInd
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:21:18.487854+00:00
-- url     : https://prove2.me/theorems/07fcc051-6e27-58f1-9f65-bececa73632e
-- title:
--   The Dirichlet series of copInd at 2w is L(2w, chi0)
-- statement:
--   The Dirichlet series of $copInd$ at $2w$ is $L(2w, \chi _0)$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `ElemMellin`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/ElemMellin.lean#L37-L53

import Definitions.hex_64.hex_88.Def_Young_Hybrid_ElemMellin
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Definitions.hex_9d.hex_4e.Def_Young_Hybrid_GaussWeight
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_e5.hex_2e.Def_Young_Hybrid_LFunGrowth
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

open Complex MeasureTheory
open Young
open Young.Hybrid

theorem Young.Hybrid.tsum_copInd (m : ℕ) [NeZero m] {w : ℂ} (hw : 1 / 2 < w.re) :
    ∑' n : ℕ, copInd m n * ((((n + 1 : ℕ) : ℝ) ^ 2 : ℝ) : ℂ) ^ (-w) =
      DirichletCharacter.LFunctionTrivChar m (2 * w) := by sorry
