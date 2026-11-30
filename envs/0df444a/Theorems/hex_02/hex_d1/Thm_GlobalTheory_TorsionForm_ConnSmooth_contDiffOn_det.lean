-- Prove2me | Theorems.hex_02.hex_d1.Thm_GlobalTheory_TorsionForm_ConnSmooth_contDiffOn_det
-- name    : GlobalTheory.TorsionForm.ConnSmooth.contDiffOn_det
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:33:39.054795+00:00
-- url     : https://prove2.me/theorems/02d11bc3-0bda-4f8b-a45b-6e8639389d50
-- title:
--   Conn Smooth: cont Diff On det
-- statement:
--   The Conn Smooth construction uses the cont Diff On det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConnectionFormSmooth.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConnectionFormSmooth.lean#L16-L19

import Mathlib
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_c5.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormSmoothOnCover
import Definitions.hex_6e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectionFormSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.ConnSmooth
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}

theorem GlobalTheory.TorsionForm.ConnSmooth.contDiffOn_det {B : Set E} {A : E → Matrix (Fin g) (Fin g) ℂ}
    (hA : ∀ i j, ContDiffOn ℝ ∞ (fun b => A b i j) B) : ContDiffOn ℝ ∞ (fun b => (A b).det) B := by sorry
