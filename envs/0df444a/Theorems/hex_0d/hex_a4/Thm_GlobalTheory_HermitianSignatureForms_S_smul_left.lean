-- Prove2me | Theorems.hex_0d.hex_a4.Thm_GlobalTheory_HermitianSignatureForms_S_smul_left
-- name    : GlobalTheory.HermitianSignatureForms.S_smul_left
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:08:28.816279+00:00
-- url     : https://prove2.me/theorems/0da4dccf-d2f6-58d0-9f5f-d712db8272c2
-- title:
--   Hermitian Signature Forms: S smul left
-- statement:
--   The Hermitian Signature Forms construction uses the S smul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NegDefiniteHyperplaneOfSignatureOne.lean#L32-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NegDefiniteHyperplaneOfSignatureOne.lean#L32-L35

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

theorem GlobalTheory.HermitianSignatureForms.S_smul_left (c : ℂ) (H : Matrix (Fin n) (Fin n) ℂ) (x y : Fin n → ℂ) :
    S H (c • x) y = (starRingEnd ℂ) c * S H x y := by sorry
