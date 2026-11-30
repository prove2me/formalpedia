-- Prove2me | Theorems.hex_16.hex_60.Thm_GlobalTheory_CartanInt_UnitLog_isKC_iff_commute
-- name    : GlobalTheory.CartanInt.UnitLog.isKC_iff_commute
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:45:53.59861+00:00
-- url     : https://prove2.me/theorems/16605577-996f-5346-aa72-2804ac49c572
-- title:
--   Unit Log: is KC iff commute
-- statement:
--   The Unit Log construction uses the is KC iff commute property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsHermitianLogUnitaryBlockDiagonal.lean#L40-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsHermitianLogUnitaryBlockDiagonal.lean#L40-L52

import Mathlib
import Definitions.hex_cb.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StarMulOfMemKc
import Definitions.hex_74.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHermitianLogUnitaryBlockDiagonal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CartanInt GlobalTheory.CartanInt.UnitLog
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.PolarU GlobalTheory.IndefiniteRowSideFullHecke.CartanCoshPower GlobalTheory.CartanInt Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator

theorem GlobalTheory.CartanInt.UnitLog.isKC_iff_commute {p q : ℕ} (X : Mat p q) : IsKC X ↔ Commute X (Formalism.UG.Jpq p q) := by sorry
