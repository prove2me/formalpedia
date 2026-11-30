-- Prove2me | Theorems.hex_1b.hex_2a.Thm_GroundTheory_LocalField_FormalGroup_algEquiv_psEval_coe
-- name    : GroundTheory.LocalField.FormalGroup.algEquiv_psEval_coe
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T12:09:44.928053+00:00
-- url     : https://prove2.me/theorems/1b2affe0-1f78-5c3d-bb0f-4644bae083b3
-- title:
--   Formal Group: alg Equiv ps Eval coe
-- statement:
--   The Formal Group construction uses the alg Equiv ps Eval coe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTateTowerMaps.lean#L133-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTateTowerMaps.lean#L133-L144

import Mathlib
import Definitions.hex_18.hex_99.Def_GroundTheory_LocalFields_LubinTatePrimitive
import Definitions.hex_5a.hex_b4.Def_GroundTheory_LocalFields_LubinTateTowerMaps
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
open IntermediateField
open GroundTheory GroundTheory.LocalField
open ValuativeRel
open GroundTheory.LocalField.FormalGroup
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [Algebra.IsAlgebraic K Ω]
variable {π : 𝒪[K]} (hπ : Irreducible π) {f g : PowerSeries 𝒪[K]}

theorem GroundTheory.LocalField.FormalGroup.algEquiv_psEval_coe {E : IntermediateField K Ω} [FiniteDimensional K E]
    (τ : E ≃ₐ[K] E) (φ : PowerSeries 𝒪[K]) (z : E) (hz : valuation Ω (z : Ω) < 1)
    (hmem : psEval φ (fun _ => (z : Ω)) ∈ E) :
    ((τ ⟨psEval φ (fun _ => (z : Ω)), hmem⟩ : E) : Ω) = psEval φ (fun _ => ((τ z : E) : Ω)) := by sorry
