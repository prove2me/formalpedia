-- Prove2me | Theorems.hex_13.hex_2c.Thm_Young_Hybrid_summable_pairCoef_dualW
-- name    : Young.Hybrid.summable_pairCoef_dualW
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:46:09.879703+00:00
-- url     : https://prove2.me/theorems/132c86a5-6d13-5082-b237-5526e008020b
-- title:
--   Lemma summable_pairCoef_dualW (module PairSplit)
-- statement:
--   An auxiliary lemma of the formalisation, stated exactly by the Lean declaration below (no prose statement exists in the source; the formal statement is authoritative):
--
--   ```lean
--   theorem summable_pairCoef_dualW {q M : ℕ} [NeZero q] [NeZero M] (χs : DirichletCharacter ℂ q)
--       {χ : DirichletCharacter ℂ M} (u : ℝ) {N : ℝ} (hN : 0 < N) {ε : ℝ} (hε : 0 < ε)
--       (hε2 : ε ≤ 1 / 2) (a : ℂ) :
--       Summable fun c : CopPair ↦ pairCoef χ u c.1 * (a * dualW q M χs u N (-ε) (xc c))
--   ```
--
--   It is used in the proofs of `Young.Hybrid.pairKernel_mob`, `Young.Hybrid.piece_split`.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `PairSplit`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/PairSplit.lean#L175-L192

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

theorem Young.Hybrid.summable_pairCoef_dualW {q M : ℕ} [NeZero q] [NeZero M] (χs : DirichletCharacter ℂ q)
    {χ : DirichletCharacter ℂ M} (u : ℝ) {N : ℝ} (hN : 0 < N) {ε : ℝ} (hε : 0 < ε)
    (hε2 : ε ≤ 1 / 2) (a : ℂ) :
    Summable fun c : CopPair ↦ pairCoef χ u c.1 * (a * dualW q M χs u N (-ε) (xc c)) := by sorry
