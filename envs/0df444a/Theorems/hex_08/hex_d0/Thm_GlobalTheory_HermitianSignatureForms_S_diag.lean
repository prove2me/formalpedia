-- Prove2me | Theorems.hex_08.hex_d0.Thm_GlobalTheory_HermitianSignatureForms_S_diag
-- name    : GlobalTheory.HermitianSignatureForms.S_diag
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:09:14.30017+00:00
-- url     : https://prove2.me/theorems/08d009d0-17e6-5c2e-a839-0e2f30b0bb79
-- title:
--   Hermitian Signature Forms: S diag
-- statement:
--   The Hermitian Signature Forms construction uses the S diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NegDefiniteHyperplaneOfSignatureOne.lean#L53-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NegDefiniteHyperplaneOfSignatureOne.lean#L53-L60

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_10.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegDefiniteHyperplaneOfSignatureOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.LKCx
open scoped TensorProduct
open GlobalTheory GlobalTheory.HermitianSignatureForms
variable {n : ℕ}

theorem GlobalTheory.HermitianSignatureForms.S_diag (d : Fin n → ℝ) (x : Fin n → ℂ) :
    (S (diagonal (fun i => (d i : ℂ))) x x).re = ∑ i, d i * ‖x i‖ ^ 2 := by sorry
