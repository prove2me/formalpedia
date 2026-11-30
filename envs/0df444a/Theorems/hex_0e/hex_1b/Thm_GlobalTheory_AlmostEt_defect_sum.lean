-- Prove2me | Theorems.hex_0e.hex_1b.Thm_GlobalTheory_AlmostEt_defect_sum
-- name    : GlobalTheory.AlmostEt.defect_sum
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:07:53.031487+00:00
-- url     : https://prove2.me/theorems/0e1b0813-0ab2-4d70-9775-25c04dcc926d
-- title:
--   Almost Et: defect sum
-- statement:
--   The Almost Et construction uses the defect sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDerivationOnExtensionCubeDefect.lean#L70-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDerivationOnExtensionCubeDefect.lean#L70-L83

import Mathlib
import Definitions.hex_07.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsTrDataGaussianIntOne
import Definitions.hex_68.hex_59.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDerivationOnExtensionCubeDefect
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AlmostEt
variable {A S M : Type} [CommRing A] [CommRing S] [Algebra A S] [AddCommGroup M] [Module S M]
variable {B C : Subalgebra A S} {tr : S → S} {n : ℕ} {a b : Fin n → S} {e : S} {D : S → M}

theorem GlobalTheory.AlmostEt.defect_sum (h : IsTrData B C tr a b e) (hD : IsDerOn B D) {x : S} (hx : x ∈ C)
    (c : Fin n → S) (hc : ∀ i, c i ∈ B) :
    trTwistDefect tr a b D x (∑ i, c i * a i) = ∑ i, c i • trTwistDefect tr a b D x (a i) := by sorry
