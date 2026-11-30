-- Prove2me | Theorems.hex_3a.hex_4f.Thm_GlobalTheory_NatQuot_quot_pow_maximalIdeal_discrete_finite
-- name    : GlobalTheory.NatQuot.quot_pow_maximalIdeal_discrete_finite
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:15:55.191491+00:00
-- url     : https://prove2.me/theorems/3a4f481d-f7d6-47b7-80b7-4a33d2b2f5e1
-- title:
--   Nat Quot: quot pow maximal Ideal discrete finite
-- statement:
--   The Nat Quot construction uses the quot pow maximal Ideal discrete finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/QuotPowMaximalIdealDiscreteFinite.lean#L9-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/QuotPowMaximalIdealDiscreteFinite.lean#L9-L30

import Mathlib
import Definitions.hex_ed.hex_ca.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_LatDefs
import Definitions.hex_22.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BijectiveOfRetract
import Definitions.hex_04.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_QuotPowMaximalIdealDiscreteFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Gal Formalism.RepresentationBoundsCohomology.LOC ReciprocityTheory.ChartRestriction.T2 GlobalTheory.FunctorialityH2
open GlobalTheory GlobalTheory.NatQuot

theorem GlobalTheory.NatQuot.quot_pow_maximalIdeal_discrete_finite :
    ∀ {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [TopologicalSpace O]
      [IsTopologicalRing O], PadicCoeff p O → ∀ k : ℕ,
      DiscreteTopology (O ⧸ IsLocalRing.maximalIdeal O ^ k) ∧ Finite (O ⧸ IsLocalRing.maximalIdeal O ^ k) := by sorry
