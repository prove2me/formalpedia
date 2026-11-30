-- Prove2me | Theorems.hex_26.hex_b2.Thm_GlobalTheory_FiniteColength_finrank_quotient_eq_of_existsUnique
-- name    : GlobalTheory.FiniteColength.finrank_quotient_eq_of_existsUnique
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:04:48.056604+00:00
-- url     : https://prove2.me/theorems/26b231e1-ad89-5eb4-ac86-c0d5a243999b
-- title:
--   Finite Colength: finrank quotient eq of exists Unique
-- statement:
--   The Finite Colength construction uses the finrank quotient eq of exists Unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ExistsFiniteBasisPowerSeriesSubstFiniteColength.lean#L9-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ExistsFiniteBasisPowerSeriesSubstFiniteColength.lean#L9-L49

import Mathlib
import Definitions.hex_77.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosure
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_a7.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsFiniteBasisPowerSeriesSubstFiniteColength
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing MvPowerSeries
open GlobalTheory GlobalTheory.FiniteColength

theorem GlobalTheory.FiniteColength.finrank_quotient_eq_of_existsUnique {R : Type} [CommRing R] [Nontrivial R] {σ τ : Type}
    [Fintype τ] (ψ : MvPowerSeries τ R →ₐ[R] MvPowerSeries σ R) {n : ℕ}
    (e : Fin n → MvPowerSeries σ R)
    (he : ∀ g, ∃! c : Fin n → MvPowerSeries τ R, g = ∑ i, ψ (c i) * e i) :
    Module.finrank R (MvPowerSeries σ R ⧸ Ideal.span (Set.range fun j => ψ (X j))) = n := by sorry
