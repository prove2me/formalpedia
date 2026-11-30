-- Prove2me | Theorems.hex_16.hex_12.Thm_GlobalTheory_T_quotient_maximalIdeal_pow_discrete_and_finite
-- name    : GlobalTheory.T.quotient_maximalIdeal_pow_discrete_and_finite
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:08:01.40935+00:00
-- url     : https://prove2.me/theorems/1612ed83-8c37-5887-896c-b4d102e65d03
-- title:
--   T: quotient maximal Ideal pow discrete and finite
-- statement:
--   The T construction uses the quotient maximal Ideal pow discrete and finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/QuotPowMaximalIdealDiscreteFiniteStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/QuotPowMaximalIdealDiscreteFiniteStatement.lean#L7-L8

import Mathlib
import Definitions.hex_04.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_QuotPowMaximalIdealDiscreteFinite
import Definitions.hex_ed.hex_ca.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_LatDefs
import Definitions.hex_22.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BijectiveOfRetract
import Definitions.hex_4d.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_QuotPowMaximalIdealDiscreteFiniteStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Gal Formalism.RepresentationBoundsCohomology.LOC ReciprocityTheory.ChartRestriction.T2 GlobalTheory.FunctorialityH2
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.quotient_maximalIdeal_pow_discrete_and_finite : ∀ {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [TopologicalSpace O] [IsTopologicalRing O], PadicCoeff p O → ∀ k : ℕ, DiscreteTopology (O ⧸ IsLocalRing.maximalIdeal O ^ k) ∧ Finite (O ⧸ IsLocalRing.maximalIdeal O ^ k) := by sorry
