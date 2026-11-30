-- Prove2me | Theorems.hex_1a.hex_95.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartConstantsDetermined_pointOf_mem_c22e4e207d11
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartConstantsDetermined_pointOf_mem_c22e4e207d11
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:21:46.794877+00:00
-- url     : https://prove2.me/theorems/1a9588a6-2380-438c-bf9d-ad83f27390f1
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Constants Determined point Of mem c22e4e207d11: P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Constants Determined point Of mem c22e
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Constants Determined point Of mem c22e4e207d11 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Chart Constants Determined point Of mem c22e4e207d11 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartConstantsDetermined.lean#L59-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChartConstantsDetermined.lean#L59-L67

import Mathlib
import Definitions.hex_52.hex_be.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsChartConstantsDetermined
import Definitions.hex_01.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChartConstantsDetermined
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry NumberField
open GroundTheory.Heights₂.Heights.HilbertSamuel.ChartConstantsDetermined
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
variable (F : Type) [Field F] [NumberField F] [Algebra F Ω]
variable {F}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartConstantsDetermined_pointOf_mem_c22e4e207d11 (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) (hc : ∀ k, y ⟨k, c k⟩ ≠ 0)
    (w : ↥(chartRingZ y c ⊔ intsIn F Ω) →+* ℂ) : pointOf y c w ∈ mcPts (mCoordIdeal y) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ChartConstantsDetermined».«pointOf_mem» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartConstantsDetermined_pointOf_mem_c22e4e207d11
