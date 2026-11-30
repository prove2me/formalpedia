-- Prove2me | Theorems.hex_23.hex_4d.Thm_CompanionTheory_D_gk_HC_unit_bd_A
-- name    : CompanionTheory.D.gk.HC.unit_bd_A
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T16:42:13.247873+00:00
-- url     : https://prove2.me/theorems/234d6c58-da81-5ea7-a9dc-aa13325f6bd7
-- title:
--   HC: unit bd A
-- statement:
--   The HC construction uses the unit bd A property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/AnalyticIntertwiners/CommutatorAdjointHolds.lean#L37-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/AnalyticIntertwiners/CommutatorAdjointHolds.lean#L37-L74

import Definitions.hex_98.hex_13.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_NilpotentOfPowerTraces
import Definitions.hex_81.hex_09.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_CommutatorAdjointHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Topology Filter
open scoped InnerProductSpace NNReal ENNReal
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.HC
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool}
variable {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M] {E : Fin n → Fin n → Module.End ℂ M}

theorem CompanionTheory.D.gk.HC.unit_bd_A (hE : IsGlRep E) (hU : IsInfUnitary ε E) {V : Submodule ℂ M} (hVf : FiniteDimensional ℂ V)
    (hVK : IsKStableSub ε E V) {c : ℝ} (hc : ∀ v, casimir E v = (c : ℂ) • v) :
    ∃ D : ℝ, 0 < D ∧ ∀ (k : ℕ), ∀ x ∈ layer ε E V k, ∀ a b,
      E a b x ∈ layer ε E V (k + 1) ∧ ‖E a b x‖ ≤ D * (k + 1) * ‖x‖ := by sorry
