-- Prove2me | Theorems.hex_01.hex_be.Thm_GlobalTheory_PrimesAboveExistence_sup_eq_top_of_le_maximal
-- name    : GlobalTheory.PrimesAboveExistence.sup_eq_top_of_le_maximal
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:24:19.765803+00:00
-- url     : https://prove2.me/theorems/01be76f9-91c6-5c09-b9b4-24134c7ac283
-- title:
--   Primes Above Existence: sup eq top of le maximal
-- statement:
--   The Primes Above Existence construction uses the sup eq top of le maximal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SupEqTopOfLeMaximal.lean#L9-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SupEqTopOfLeMaximal.lean#L9-L15

import Mathlib
import Definitions.hex_a4.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ZetaValueIdeals
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_bb.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SupEqTopOfLeMaximal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.PrimesAboveExistence

theorem GlobalTheory.PrimesAboveExistence.sup_eq_top_of_le_maximal {R : Type} [CommRing R] {A B I : Ideal R}
    (h : ∀ M : Ideal R, M.IsMaximal → B ≤ M → A ≤ M) (hA : I ⊔ A = ⊤) : I ⊔ B = ⊤ := by sorry
