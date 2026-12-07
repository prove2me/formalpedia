-- Prove2me | Theorems.hex_02.hex_d0.Thm_GlobalTheory_CxForm_DensPow_sum_pow_card
-- name    : GlobalTheory.CxForm.DensPow.sum_pow_card
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T19:19:24.145392+00:00
-- url     : https://prove2.me/theorems/02d0f55d-1693-55f1-9c36-bd1ae3a5f03b
-- title:
--   Dens Pow: sum pow card
-- statement:
--   The Dens Pow construction uses the sum pow card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TopPowerHermitianFormDensity.lean#L93-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TopPowerHermitianFormDensity.lean#L93-L105

import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_c1.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopPowerHermitianFormDensity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CxForm
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CxForm GlobalTheory.CxForm.DensPow
variable {n : ℕ}

theorem GlobalTheory.CxForm.DensPow.sum_pow_card {R ι : Type*} [CommRing R] [DecidableEq ι] (f : ι → R) (hf : ∀ a, f a * f a = 0) (s : Finset ι) :
    (∀ m, (∑ a ∈ s, f a) ^ (s.card + 1 + m) = 0) ∧ (∑ a ∈ s, f a) ^ s.card = (s.card.factorial : R) * ∏ a ∈ s, f a := by sorry
