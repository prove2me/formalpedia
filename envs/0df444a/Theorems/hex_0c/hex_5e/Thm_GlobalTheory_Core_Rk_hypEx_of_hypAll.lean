-- Prove2me | Theorems.hex_0c.hex_5e.Thm_GlobalTheory_Core_Rk_hypEx_of_hypAll
-- name    : GlobalTheory.Core.Rk.hypEx_of_hypAll
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:59:40.151894+00:00
-- url     : https://prove2.me/theorems/0c5e0114-4b93-5eab-8bf9-472d123addb4
-- title:
--   Rk: hyp Ex of hyp All
-- statement:
--   The Rk construction uses the hyp Ex of hyp All property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/RealisedChainTorusEq.lean#L322-L325
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/RealisedChainTorusEq.lean#L322-L325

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
variable (Fam : ℝ → Type 1) (Cl : ∀ ε, Fam ε → Prop) (pts : ∀ ε, Fam ε → Pts) (Form : ℝ → Pts → Prop)

theorem GlobalTheory.Core.Rk.hypEx_of_hypAll (h : HypAll Fam Cl pts Form) (hi : ClsInhabited Fam Cl) : HypEx Fam Cl pts Form := by sorry
