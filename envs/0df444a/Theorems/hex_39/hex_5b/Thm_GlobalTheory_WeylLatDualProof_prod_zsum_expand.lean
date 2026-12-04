-- Prove2me | Theorems.hex_39.hex_5b.Thm_GlobalTheory_WeylLatDualProof_prod_zsum_expand
-- name    : GlobalTheory.WeylLatDualProof.prod_zsum_expand
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:56:00.224191+00:00
-- url     : https://prove2.me/theorems/395bcf2d-9f6e-59c8-b57b-31fe3bfee4cc
-- title:
--   Weyl Lat Dual Proof: prod zsum expand
-- statement:
--   The Weyl Lat Dual Proof construction uses the prod zsum expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IntegralMinorsIffBasis.lean#L10-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IntegralMinorsIffBasis.lean#L10-L19

import Mathlib
import Definitions.hex_bc.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IncreasingRowChoicePerColumn
import Definitions.hex_10.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralMinorsIffBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.WeylLatDualProof

theorem GlobalTheory.WeylLatDualProof.prod_zsum_expand {A : Type*} [CommRing A] {L : Type*} [Fintype L] [DecidableEq L]
    {α β : L → Type*} [∀ s, Fintype (β s)] (f : ∀ s, α s → A) (g : ∀ s, β s → A)
    (c : ∀ s, α s → β s → ℤ) (h : ∀ s j, f s j = ∑ k, c s j k • g s k) (j : ∀ s, α s) :
    ∏ s, f s (j s) = ∑ κ : (∀ s, β s), (∏ s, c s (j s) (κ s)) • ∏ s, g s (κ s) := by sorry
