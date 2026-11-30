-- Prove2me | Theorems.hex_2f.hex_63.Thm_DiscreteGroups_sglob_LConvGenF_exists_avg_notMem
-- name    : DiscreteGroups.sglob.LConvGenF.exists_avg_notMem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:04:38.806693+00:00
-- url     : https://prove2.me/theorems/2f63f15c-b519-5fc5-9444-814dadaa1292
-- title:
--   LConv Gen F: exists avg not Mem
-- statement:
--   The LConv Gen F construction uses the exists avg not Mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/ExistsAvgNotMem.lean#L21-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/ExistsAvgNotMem.lean#L21-L30

import Definitions.hex_a0.hex_73.Def_Development_DiscreteGroups_GlobalIrreducibility_DualSumEqZero
import Definitions.hex_d0.hex_74.Def_Development_DiscreteGroups_GlobalIrreducibility_ExistsAvgNotMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.deprecated false
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option linter.style.longLine false
set_option linter.unusedSimpArgs false
open GlobalTheory.SplitWeil ValuativeRel
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConvGenF
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable (ψ : AddChar k Circle) (σ : k → V →ₗ[ℂ] V) {c : kˣ} (hc : HasConductor ψ c)
include hc

theorem DiscreteGroups.sglob.LConvGenF.exists_avg_notMem (W : Submodule ℂ V) {s t : kˣ} {x : V} (hx : ∀ h ∈ ball s, σ h x = x)
    (hxW : x ∉ W) : ∃ ξ ∈ ball (c * s⁻¹), avg ψ σ s t ξ x ∉ W := by sorry
