-- Prove2me | Theorems.hex_0f.hex_02.Thm_GlobalTheory_HermitianSignatureForms_psiR_star
-- name    : GlobalTheory.HermitianSignatureForms.psiR_star
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:09:30.229557+00:00
-- url     : https://prove2.me/theorems/0f02bc0e-9ef5-53a0-9e3b-3bf9437a07a8
-- title:
--   Hermitian Signature Forms: psi R star
-- statement:
--   The Hermitian Signature Forms construction uses the psi R star property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NegDefiniteHyperplaneOfSignatureOne.lean#L270-L278
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NegDefiniteHyperplaneOfSignatureOne.lean#L270-L278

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
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.HermitianSignatureForms.psiR_star (G : HTGroup p) (w : InfinitePlace G.F) (x : ℝ ⊗[ℚ] G.C) :
    G.psiR w (starT G.star ℝ x).unop = (G.gram w)⁻¹ * (G.psiR w x)ᴴ * G.gram w := by sorry
