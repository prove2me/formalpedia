-- Prove2me | Theorems.hex_19.hex_46.Thm_GlobalTheory_GLm_Stages_inR_iff
-- name    : GlobalTheory.GLm.Stages.inR_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:40:29.394289+00:00
-- url     : https://prove2.me/theorems/194665d6-976f-5862-a433-c79650a9abac
-- title:
--   Stages: in R iff
-- statement:
--   The Stages construction uses the in R iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MirabolicInductionPhiPlusInductionFromBlockUni.lean#L182-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MirabolicInductionPhiPlusInductionFromBlockUni.lean#L182-L215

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

theorem GlobalTheory.GLm.Stages.inR_iff {i n : ℕ} (A : Mt g n) :
    InR i A ↔ ∀ a b : Fin n, i ≤ (a : ℕ) → (b : ℕ) ≤ a → A a b = (1 : Mt g n) a b := by sorry
