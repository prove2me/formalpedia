-- Prove2me | Theorems.hex_1a.hex_79.Thm_GlobalTheory_GLq_Model_isIrr_one
-- name    : GlobalTheory.GLq.Model.isIrr_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T21:03:03.181288+00:00
-- url     : https://prove2.me/theorems/1a799ea8-1a0c-4c59-9adc-66c9557ec512
-- title:
--   Model: is Irr one
-- statement:
--   The Model construction uses the is Irr one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/MemRootsBarXSubC.lean#L299-L307
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/MemRootsBarXSubC.lean#L299-L307

import Mathlib
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_a4.hex_47.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemRootsBarXSubC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.Model
open Polynomial Formalism.CyclotomicNorms
variable (g : ℕ) [hg : Fact g.Prime]
open Formalism.MainNotions.ArithmeticCylinders
variable {g}

theorem GlobalTheory.GLq.Model.isIrr_one {G : Type} [Group G] [Fintype G] : IsIrr (fun _ : G => (1 : ℂ)) := by sorry
