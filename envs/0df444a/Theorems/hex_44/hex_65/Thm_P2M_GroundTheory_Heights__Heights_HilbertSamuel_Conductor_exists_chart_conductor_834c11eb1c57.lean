-- Prove2me | Theorems.hex_44.hex_65.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_Conductor_exists_chart_conductor_834c11eb1c57
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_Conductor_exists_chart_conductor_834c11eb1c57
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T15:14:46.907146+00:00
-- url     : https://prove2.me/theorems/4465971f-65a5-5fc8-9296-4671a6354537
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Conductor exists chart conductor 834c11eb1c57: P2 M Ground Theory Heights  Heights Hilbert Samuel Conductor exists chart conductor 834c11eb1c57
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Conductor exists chart conductor 834c11eb1c57 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Conductor exists chart conductor 834c11eb1c57 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PConductor.lean#L54-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PConductor.lean#L54-L88

import Mathlib
import Definitions.hex_a3.hex_3d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_TargetSt
import Definitions.hex_a4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_PFiniteIntegralClosure
import Definitions.hex_65.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionBounded
import Definitions.hex_ca.hex_81.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNmSectionsRational
import Definitions.hex_70.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSecEq
import Definitions.hex_ff.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PConductor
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.Conductor
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_Conductor_exists_chart_conductor_834c11eb1c57 (y : (Σ k, ι k) → Ω) (hbir : Birational y) (c : ∀ k, ι k)
    (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) :
    ∃ (δ : K → ℕ) (F : MRing ι), IsMultiHomog F δ ∧ aeval y F ≠ 0 ∧
      ∀ x ∈ integralClosure (chartRingZ y c) Ω, aeval y F * invMon y c δ * x ∈ chartRingZ y c := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«Conductor».«exists_chart_conductor» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_Conductor_exists_chart_conductor_834c11eb1c57
