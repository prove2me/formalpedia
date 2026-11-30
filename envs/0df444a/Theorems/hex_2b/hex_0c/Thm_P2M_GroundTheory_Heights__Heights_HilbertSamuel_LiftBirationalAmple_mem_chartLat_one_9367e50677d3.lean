-- Prove2me | Theorems.hex_2b.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalAmple_mem_chartLat_one_9367e50677d3
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalAmple_mem_chartLat_one_9367e50677d3
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:38:54.850718+00:00
-- url     : https://prove2.me/theorems/2b0c51b0-6de3-57b7-8119-8ebe2563ff55
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Birational Ample mem chart Lat one 9367e50677d3: P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Birational Ample mem chart Lat one 9367
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Birational Ample mem chart Lat one 9367e50677d3 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Birational Ample mem chart Lat one 9367e50677d3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLiftBirationalAmple.lean#L22-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLiftBirationalAmple.lean#L22-L27

import Mathlib
import Definitions.hex_28.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsLiftBirationalAmple
import Definitions.hex_c1.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGeneratedNonzeroSection
import Definitions.hex_39.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenOnFibres
import Definitions.hex_e4.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLiftBirationalAmple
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.LiftBirationalAmple
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
  (y : (Σ k, ι k) → Ω)

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalAmple_mem_chartLat_one_9367e50677d3 {a : K → ℤ} {s : Ω} :
    s ∈ chartLat y a 1 ↔
      ∀ c : ∀ k, ι k, (∀ k, y ⟨k, c k⟩ ≠ 0) → s * ∏ k, y ⟨k, c k⟩ ^ (-a k) ∈ chartRingZ y c := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«LiftBirationalAmple».«mem_chartLat_one» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalAmple_mem_chartLat_one_9367e50677d3
