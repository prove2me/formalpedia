-- Prove2me | Theorems.hex_26.hex_1d.Thm_Young_Hybrid_norm_dualFac0_one_sub_le
-- name    : Young.Hybrid.norm_dualFac0_one_sub_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:52:17.047841+00:00
-- url     : https://prove2.me/theorems/261d9c3c-6482-537f-aa66-1e62c77434ea
-- title:
--   The bound for D0 on the line Re s = 1 - eps
-- statement:
--   **The bound for $D_0$ on the line $Re s = 1 - \varepsilon $**, uniform in $u$.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `SepLine`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/SepLine.lean#L106-L185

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
import Definitions.hex_df.hex_77.Def_Young_Hybrid_SepLine
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

open Complex MeasureTheory
open Young
open Young.Hybrid

theorem Young.Hybrid.norm_dualFac0_one_sub_le {q M : ℕ} [NeZero q] [NeZero M] (ξ : DirichletCharacter ℂ q)
    {ε : ℝ} (hε : 0 < ε) (hε2 : ε < 1 / 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u N y : ℝ), 0 < N →
      ‖dualFac0 q M ξ u N (lineS ε y)‖ ≤ C * N ^ (1 - ε) * (q : ℝ) ^ (2 * ε - 1) * (1 + |y|) ^ 3 := by sorry
