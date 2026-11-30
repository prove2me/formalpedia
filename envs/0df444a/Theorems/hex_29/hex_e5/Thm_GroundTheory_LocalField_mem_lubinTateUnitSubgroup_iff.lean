-- Prove2me | Theorems.hex_29.hex_e5.Thm_GroundTheory_LocalField_mem_lubinTateUnitSubgroup_iff
-- name    : GroundTheory.LocalField.mem_lubinTateUnitSubgroup_iff
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T13:28:19.104348+00:00
-- url     : https://prove2.me/theorems/29e5cc88-d0b9-4d18-900c-fa299b60c768
-- title:
--   Local Field: mem lubin Tate Unit Subgroup iff
-- statement:
--   The Local Field construction uses the mem lubin Tate Unit Subgroup iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ConductorLubinTate.lean#L174-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ConductorLubinTate.lean#L174-L186

import Mathlib
import Definitions.hex_50.hex_9b.Def_GroundTheory_LocalFields_ConductorFormalGroup
import Definitions.hex_18.hex_99.Def_GroundTheory_LocalFields_LubinTatePrimitive
import Definitions.hex_5a.hex_b4.Def_GroundTheory_LocalFields_LubinTateTowerMaps
import Definitions.hex_77.hex_08.Def_GroundTheory_LocalFields_LubinTateLimitGalois
import Definitions.hex_db.hex_90.Def_GroundTheory_LocalFields_SeparableClosureValuation
import Definitions.hex_4f.hex_29.Def_GroundTheory_LocalFields_Monogenic
import Definitions.hex_f4.hex_29.Def_GroundTheory_LocalFields_Different
import Definitions.hex_f4.hex_82.Def_GroundTheory_LocalFields_UpperNumbering
import Definitions.hex_05.hex_7c.Def_GroundTheory_LocalFields_ConductorLubinTate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel IsDiscreteValuationRing GroundTheory.LocalField.FormalGroup
open GroundTheory GroundTheory.LocalField
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [Algebra.IsAlgebraic K Ω] [IsSepClosed Ω]
variable {π : 𝒪[K]} (hπ : Irreducible π) {f : PowerSeries 𝒪[K]}

theorem GroundTheory.LocalField.mem_lubinTateUnitSubgroup_iff (hf : IsLubinTateSeries π f) {n j : ℕ} (hj : j ≤ n)
    (σ : lubinTateField Ω hπ hf n ≃ₐ[K] lubinTateField Ω hπ hf n) (u : 𝒪[K]ˣ)
    (hσ : lubinTateGalEquiv hπ hf n σ = unitsMk π n u) :
    σ ∈ lubinTateUnitSubgroup hπ hf n j ↔ u ∈ unitFiltration K j := by sorry
