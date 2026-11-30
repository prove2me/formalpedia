-- Prove2me | Theorems.hex_28.hex_c4.Thm_GlobalTheory_SimSign_sum_pos
-- name    : GlobalTheory.SimSign.sum_pos
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T23:27:38.727261+00:00
-- url     : https://prove2.me/theorems/28c46678-078a-501f-803c-9e80da5c46a7
-- title:
--   Sim Sign: sum pos
-- statement:
--   The Sim Sign construction uses the sum pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HopfOrderScalarExtension.lean#L64-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HopfOrderScalarExtension.lean#L64-L78

import Mathlib
import Definitions.hex_ef.hex_68.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RealPointsToUnitaryGroupVal
import Definitions.hex_5a.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankLeCardOfVanish
import Definitions.hex_85.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HopfOrderScalarExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.LKTrip GlobalTheory.HTBetti GlobalTheory.Kg
open scoped TensorProduct Matrix.Norms.L2Operator
noncomputable section
open GlobalTheory GlobalTheory.SimSign
open Matrix
variable {n : ℕ}

theorem GlobalTheory.SimSign.sum_pos (h : Matrix (Fin n) (Fin n) ℂ) (hh : h.IsHermitian) (w : {i // 0 < hh.eigenvalues i} → ℂ)
    (hw : w ≠ 0) : 0 < ∑ i, hh.eigenvalues i * Complex.normSq (extZero (fun i => 0 < hh.eigenvalues i) w i) := by sorry
