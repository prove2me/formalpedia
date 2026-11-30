-- Prove2me | Theorems.hex_2b.hex_61.Thm_GlobalTheory_RegSS_form_conj_symm
-- name    : GlobalTheory.RegSS.form_conj_symm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T07:04:18.482229+00:00
-- url     : https://prove2.me/theorems/2b6151b2-535d-5a79-9695-23d1cdc9a61f
-- title:
--   Reg SS: form conj symm
-- statement:
--   The Reg SS construction uses the form conj symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HermitianTraceFormOfTraceFormPerfect.lean#L15-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HermitianTraceFormOfTraceFormPerfect.lean#L15-L23

import Mathlib
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_a5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NotCompactOfIdempotent
import Definitions.hex_58.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HermitianTraceFormOfTraceFormPerfect
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.UG GlobalTheory.IndefiniteRowSideFullHecke.CentralizerTensorForms
open GlobalTheory GlobalTheory.RegSS
variable {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.RegSS.form_conj_symm (σ : A →+* A) (hσ : ∀ x, σ (σ x) = x) {J : Matrix n n A}
    (hJ : IsHerm σ J) (a b : n → A) : σ (form σ J b a) = form σ J a b := by sorry
