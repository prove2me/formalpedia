-- Prove2me | Theorems.hex_31.hex_95.Thm_GlobalTheory_Core_Rk_Pts_RKWin_rkRoom
-- name    : GlobalTheory.Core.Rk.Pts.RKWin.rkRoom
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:59:27.777406+00:00
-- url     : https://prove2.me/theorems/31952d73-0aa1-56ea-85f4-da5d7bdc79e0
-- title:
--   RKWin: rk Room
-- statement:
--   The RKWin construction uses the rk Room property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/RealisedChainTorusEq.lean#L274-L279
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/RealisedChainTorusEq.lean#L274-L279

import Mathlib
import Definitions.hex_57.hex_d5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FiniteDimensionalMram
import Definitions.hex_4c.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealisedChainTorusEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk
open Formalism.BasicNotions
open GlobalTheory.Core.Rk.Pts
variable {F : Pts}

theorem GlobalTheory.Core.Rk.Pts.RKWin.rkRoom {ε : ℝ} (h : F.RKWin) (CR CT x₁ : ℝ) (hb : ∀ x, x₁ ≤ x → ∀ (i : F.Ix x) u,
    2 * Real.log ((F.D x i).mem u).A.GamP ≤ CR * x ^ ε * (((F.D x i).R.f : ℝ) * (F.D x i).R.k) ∧
      Real.log (((F.D x i).mem u).A.T : ℝ) ≤ CT * (F.D x i).R.m * x ^ ε) : F.RKRoom ε := by sorry
