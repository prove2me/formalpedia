-- Prove2me | Theorems.hex_10.hex_92.Thm_GlobalTheory_GLm_Stages_toG_tl_surj
-- name    : GlobalTheory.GLm.Stages.toG_tl_surj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:38:52.29283+00:00
-- url     : https://prove2.me/theorems/1092a291-b249-56bf-80dc-af83c8e288e1
-- title:
--   Stages: to G tl surj
-- statement:
--   The Stages construction uses the to G tl surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MirabolicInductionPhiPlusInductionFromBlockUni.lean#L141-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MirabolicInductionPhiPlusInductionFromBlockUni.lean#L141-L151

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_fd.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MirabolicInductionPhiPlusInductionFromBlockUni
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.Stages
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
variable {g : ℕ} [Fact g.Prime]

theorem GlobalTheory.GLm.Stages.toG_tl_surj {m : ℕ} (y : Gn g m) : ∃ p ∈ mir g (m + 1), toG (tl m (p : Mt g (m + 1))) = y := by sorry
