-- Prove2me | Theorems.hex_23.hex_af.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreRelLift_coe_dehom_of_homog_152cf74122a3
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreRelLift_coe_dehom_of_homog_152cf74122a3
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:22:44.013192+00:00
-- url     : https://prove2.me/theorems/23af5512-6cbf-555a-9885-206a17648790
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Rel Lift coe dehom of homog 152cf74122a3: P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Rel Lift coe dehom of homog 152cf74122a3
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Rel Lift coe dehom of homog 152cf74122a3 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Fibre Rel Lift coe dehom of homog 152cf74122a3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PFibreRelLift.lean#L31-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PFibreRelLift.lean#L31-L34

import Mathlib
import Definitions.hex_a9.hex_b0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsFibreRelLift
import Definitions.hex_e9.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PFibreRelLift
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.FibreRelLift
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω] (y : (Σ k, ι k) → Ω) (c : ∀ k, ι k) (ℓ : ℕ)

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreRelLift_coe_dehom_of_homog_152cf74122a3 {f : MRing ι} {d : K → ℕ} (hf : IsMultiHomog f d) :
    ((dehom y c f : chartRingZ y c) : Ω) = aeval y f * ∏ k, (y ⟨k, c k⟩)⁻¹ ^ d k := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«FibreRelLift».«coe_dehom_of_homog» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreRelLift_coe_dehom_of_homog_152cf74122a3
