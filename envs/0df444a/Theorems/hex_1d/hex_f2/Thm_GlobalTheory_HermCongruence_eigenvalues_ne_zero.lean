-- Prove2me | Theorems.hex_1d.hex_f2.Thm_GlobalTheory_HermCongruence_eigenvalues_ne_zero
-- name    : GlobalTheory.HermCongruence.eigenvalues_ne_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:47:21.625033+00:00
-- url     : https://prove2.me/theorems/1df289a4-c0d0-5369-872c-349fe4acd2b8
-- title:
--   Herm Congruence: eigenvalues ne zero
-- statement:
--   The Herm Congruence construction uses the eigenvalues ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianCongrOfPositiveIndexEq.lean#L13-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianCongrOfPositiveIndexEq.lean#L13-L18

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_82.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianCongrOfPositiveIndexEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.HermCongruence

theorem GlobalTheory.HermCongruence.eigenvalues_ne_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (hd : A.det ≠ 0)
    (i : Fin n) : hA.eigenvalues i ≠ 0 := by sorry
