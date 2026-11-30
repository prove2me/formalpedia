-- Prove2me | Theorems.hex_0c.hex_d0.Thm_GlobalTheory_FlatClosed_contDiffAt_det
-- name    : GlobalTheory.FlatClosed.contDiffAt_det
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:46:11.855927+00:00
-- url     : https://prove2.me/theorems/0cd040af-87cc-4dd9-98c7-c7aebb43adbe
-- title:
--   Flat Closed: cont Diff At det
-- statement:
--   The Flat Closed construction uses the cont Diff At det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatFormClosedOnCover.lean#L11-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatFormClosedOnCover.lean#L11-L14

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_c2.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormClosedOnCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
open GlobalTheory GlobalTheory.FlatClosed
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {x : X}

theorem GlobalTheory.FlatClosed.contDiffAt_det {ι : Type} [Fintype ι] [DecidableEq ι] {M : X → Matrix ι ι ℝ}
    (h : ∀ a b, ContDiffAt ℝ ∞ (fun y => M y a b) x) : ContDiffAt ℝ ∞ (fun y => (M y).det) x := by sorry
