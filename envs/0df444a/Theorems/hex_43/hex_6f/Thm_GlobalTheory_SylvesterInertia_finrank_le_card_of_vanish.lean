-- Prove2me | Theorems.hex_43.hex_6f.Thm_GlobalTheory_SylvesterInertia_finrank_le_card_of_vanish
-- name    : GlobalTheory.SylvesterInertia.finrank_le_card_of_vanish
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T22:39:44.454643+00:00
-- url     : https://prove2.me/theorems/436fee93-4358-5ea9-96e2-8f0d1f803642
-- title:
--   Sylvester Inertia: finrank le card of vanish
-- statement:
--   The Sylvester Inertia construction uses the finrank le card of vanish property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankLeCardOfVanish.lean#L30-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankLeCardOfVanish.lean#L30-L44

import Mathlib
import Definitions.hex_84.hex_2f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIntMulIntegral
import Definitions.hex_5a.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankLeCardOfVanish
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix
open GlobalTheory GlobalTheory.SylvesterInertia

theorem GlobalTheory.SylvesterInertia.finrank_le_card_of_vanish {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (P : Submodule ℂ (Fin n → ℂ))
    (s : Fin n → Prop) [DecidablePred s]
    (h : ∀ u ∈ P, (∀ i, s i → (U *ᵥ u) i = 0) → u = 0) :
    Module.finrank ℂ P ≤ Fintype.card {i // s i} := by sorry
