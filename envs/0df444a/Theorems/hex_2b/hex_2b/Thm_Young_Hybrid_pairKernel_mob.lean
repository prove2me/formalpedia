-- Prove2me | Theorems.hex_2b.hex_2b.Thm_Young_Hybrid_pairKernel_mob
-- name    : Young.Hybrid.pairKernel_mob
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:46:44.664055+00:00
-- url     : https://prove2.me/theorems/2b2b7d00-88cc-5bbf-82ab-b15bf335a21c
-- title:
--   The off-diagonal pair kernel as a sum over the Mobius pieces
-- statement:
--   **The off-diagonal pair kernel as a sum over the Möbius pieces.**
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `PairSplit`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/PairSplit.lean#L194-L248

import Definitions.hex_47.hex_ec.Def_Young_Hybrid_DualExpand
import Definitions.hex_26.hex_2b.Def_Young_Hybrid_DualMobius
import Definitions.hex_9f.hex_8c.Def_Young_Hybrid_DualShift
import Definitions.hex_d8.hex_6e.Def_Young_Hybrid_DualSum
import Definitions.hex_64.hex_88.Def_Young_Hybrid_ElemMellin
import Definitions.hex_31.hex_e1.Def_Young_Hybrid_FEPair
import Definitions.hex_94.hex_be.Def_Young_Hybrid_GammaDeriv
import Definitions.hex_eb.hex_58.Def_Young_Hybrid_GammaFactor
import Definitions.hex_62.hex_ba.Def_Young_Hybrid_GammaRatio
import Definitions.hex_9d.hex_4e.Def_Young_Hybrid_GaussWeight
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_e5.hex_2e.Def_Young_Hybrid_LFunGrowth
import Definitions.hex_3a.hex_80.Def_Young_Hybrid_PairSplit
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

open Complex MeasureTheory Finset
open Young
open Young.Hybrid

theorem Young.Hybrid.pairKernel_mob {q M : ℕ} [NeZero q] [NeZero M] (hqM : q ∣ M) {χs : DirichletCharacter ℂ q}
    (hp : χs.IsPrimitive) (he : χs.Even) (h1 : χs ≠ 1) (u : ℝ) {N : ℝ} (hN : 0 < N) {ε : ℝ}
    (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) :
    pairKernel (DirichletCharacter.changeLevel hqM χs) u N =
      ∑ t₁ ∈ M.primeFactors.powerset, ∑ t₂ ∈ M.primeFactors.powerset, mobCoef χs u t₁ t₂ *
        ∑' c : CopPair, pairCoef (DirichletCharacter.changeLevel hqM χs) u c.1 *
          dualW q M χs u (gN N t₁ t₂) (-ε) (xc c) := by sorry
