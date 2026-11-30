-- Prove2me | Theorems.hex_25.hex_22.Thm_GlobalTheory_GLm_OpenCell_conj_pm
-- name    : GlobalTheory.GLm.OpenCell.conj_pm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T21:24:21.599875+00:00
-- url     : https://prove2.me/theorems/2522a877-0d94-5418-bbd0-9ac9f94487d9
-- title:
--   Open Cell: conj pm
-- statement:
--   The Open Cell construction uses the conj pm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsUnitOfUniUp.lean#L41-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsUnitOfUniUp.lean#L41-L47

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_27.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsUnitOfUniUp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.OpenCell
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
variable {g : ℕ} [Fact g.Prime]

theorem GlobalTheory.GLm.OpenCell.conj_pm {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Gn g n) (i j : Fin n) :
    (((pm g σ)⁻¹ * x * pm g σ : Gn g n) : Mt g n) i j = (x : Mt g n) (σ i) (σ j) := by sorry
