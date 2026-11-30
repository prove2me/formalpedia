-- Prove2me | Theorems.hex_2b.hex_96.Thm_GlobalTheory_HermitianSignatureForms_neg_definite_of_signature_zero
-- name    : GlobalTheory.HermitianSignatureForms.neg_definite_of_signature_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:09:22.628331+00:00
-- url     : https://prove2.me/theorems/2b960cd0-22d8-52d0-8688-70e5f2a7bc0f
-- title:
--   Hermitian Signature Forms: neg definite of signature zero
-- statement:
--   The Hermitian Signature Forms construction uses the neg definite of signature zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NegDefiniteHyperplaneOfSignatureOne.lean#L215-L222
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NegDefiniteHyperplaneOfSignatureOne.lean#L215-L222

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

theorem GlobalTheory.HermitianSignatureForms.neg_definite_of_signature_zero {h : Matrix (Fin n) (Fin n) ℂ} (hh : h.IsHermitian) (hd : h.det ≠ 0)
    (hs : sigPosH hh = 0) (Z : Matrix (Fin n) (Fin n) ℂ) (hZ : IsUnit Z) (x : Fin n → ℂ) (hx : x ≠ 0) :
    (S (Zᴴ * h * Z) x x).re < 0 := by sorry
