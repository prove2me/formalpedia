-- Prove2me | Theorems.hex_1f.hex_bd.Thm_GlobalTheory_exists_valuation_bound_of_fg
-- name    : GlobalTheory.exists_valuation_bound_of_fg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:52:18.291164+00:00
-- url     : https://prove2.me/theorems/1fbd3963-56c0-5d22-8a7a-dec63ac8fb09
-- title:
--   Global Theory: exists valuation bound of fg
-- statement:
--   The Global Theory construction uses the exists valuation bound of fg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalBasisAtPrimeOfIsLattice.lean#L8-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalBasisAtPrimeOfIsLattice.lean#L8-L25

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_d8.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalBasisAtPrimeOfIsLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Matrix
open GlobalTheory

theorem GlobalTheory.exists_valuation_bound_of_fg {E : Type} [Field E] [NumberField E]
    (w : HeightOneSpectrum (𝓞 E)) {n : ℕ} {L : Submodule (𝓞 E) (Fin n → E)} (hL : L.FG) :
    ∃ C : WithZero (Multiplicative ℤ), ∀ x ∈ L, ∀ i, w.valuation E (x i) ≤ C := by sorry
