-- Prove2me | Theorems.hex_23.hex_63.Thm_CompanionTheory_D_gk_HC_actM_mem_derivedActionSpan
-- name    : CompanionTheory.D.gk.HC.actM_mem_derivedActionSpan
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T16:30:03.024495+00:00
-- url     : https://prove2.me/theorems/23630c16-292e-5f74-be28-65b53f53e36e
-- title:
--   HC: act M mem derived Action Span
-- statement:
--   The HC construction uses the act M mem derived Action Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/AnalyticIntertwiners/SubquotientNontrivial.lean#L151-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/KFiniteAnalyticVectors/AnalyticIntertwiners/SubquotientNontrivial.lean#L151-L158

import Definitions.hex_4b.hex_ce.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_Clause1
import Definitions.hex_c8.hex_0c.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_FinalAll
import Definitions.hex_d3.hex_30.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_IteratedDerivOrbit
import Definitions.hex_1e.hex_60.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_SubquotientNontrivial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.HC
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}

theorem CompanionTheory.D.gk.HC.actM_mem_derivedActionSpan (S : Submodule ℂ H) (hS : ∀ x ∈ S, x ∈ smD ε σ) (Y : Matrix (Fin n) (Fin n) ℂ) {x : H}
    (hx : x ∈ S) : ((actM (smE ε σ) Y ⟨x, hS x hx⟩ : smD ε σ) : H) ∈ derivedActionSpan S hS := by sorry
