-- Prove2me | Theorems.hex_3d.hex_1d.Thm_GlobalTheory_FirstColumnCoord_meas_blk
-- name    : GlobalTheory.FirstColumnCoord.meas_blk
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:20:07.868379+00:00
-- url     : https://prove2.me/theorems/3d1d4ecf-ac1e-5dbe-bc86-7e7891acefa4
-- title:
--   First Column Coord: meas blk
-- statement:
--   The First Column Coord construction uses the meas blk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsCoordinatesInverseFirstColumnInfiniteGL.lean#L184-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsCoordinatesInverseFirstColumnInfiniteGL.lean#L184-L187

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_34.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolEqOfAedisjoint
import Definitions.hex_a3.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingCons
import Definitions.hex_b2.hex_27.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralPiProdTwo
import Definitions.hex_a6.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsCoordinatesInverseFirstColumnInfiniteGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.OrbitTerm
noncomputable section
open GlobalTheory GlobalTheory.FirstColumnCoord
variable {k : ℕ}
variable (s : (Fin (k + 1) → ℂ) → Fin (k + 1) → Fin (k + 1) → ℂ)
variable {s} (hs : ∀ x, x ≠ 0 → (Matrix.of (s x)).det = 1 ∧ ∀ a, s x a 0 = x a)
variable {X : Type} [MeasurableSpace X]

theorem GlobalTheory.FirstColumnCoord.meas_blk {A : X → Matrix (Fin k) (Fin k) ℂ} {v : X → Fin k → ℂ}
    (hA : ∀ a b, Measurable fun p => A p a b) (hv : ∀ a, Measurable fun p => v p a) (a b) :
    Measurable fun p => blk (A p) (v p) a b := by sorry
