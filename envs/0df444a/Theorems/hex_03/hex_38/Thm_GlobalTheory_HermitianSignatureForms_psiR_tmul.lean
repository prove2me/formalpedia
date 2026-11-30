-- Prove2me | Theorems.hex_03.hex_38.Thm_GlobalTheory_HermitianSignatureForms_psiR_tmul
-- name    : GlobalTheory.HermitianSignatureForms.psiR_tmul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:08:28.580103+00:00
-- url     : https://prove2.me/theorems/0338d5df-8992-575a-9e9e-e15400406a50
-- title:
--   Hermitian Signature Forms: psi R tmul
-- statement:
--   The Hermitian Signature Forms construction uses the psi R tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NegDefiniteHyperplaneOfSignatureOne.lean#L263-L268
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NegDefiniteHyperplaneOfSignatureOne.lean#L263-L268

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

theorem GlobalTheory.HermitianSignatureForms.psiR_tmul (G : HTGroup p) (w : InfinitePlace G.F) (r : ℝ) (x : G.C) :
    G.psiR w (r ⊗ₜ x) = (r : ℂ) • G.psi w x := by sorry
