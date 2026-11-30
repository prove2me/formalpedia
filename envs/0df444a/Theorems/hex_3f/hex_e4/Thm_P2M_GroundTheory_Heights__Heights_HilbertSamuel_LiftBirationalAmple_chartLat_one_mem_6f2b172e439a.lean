-- Prove2me | Theorems.hex_3f.hex_e4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalAmple_chartLat_one_mem_6f2b172e439a
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalAmple_chartLat_one_mem_6f2b172e439a
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:14:52.768724+00:00
-- url     : https://prove2.me/theorems/3fe473f2-dbfa-5710-8d85-dbeb5958ab88
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Birational Ample chart Lat one mem 6f2b172e439a: P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Birational Ample chart Lat one mem 6f2b
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Birational Ample chart Lat one mem 6f2b172e439a construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Lift Birational Ample chart Lat one mem 6f2b172e439a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLiftBirationalAmple.lean#L47-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLiftBirationalAmple.lean#L47-L50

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
variable {y}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalAmple_chartLat_one_mem_6f2b172e439a : (1 : Ω) ∈ chartLat y 0 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«LiftBirationalAmple».«chartLat_one_mem» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalAmple_chartLat_one_mem_6f2b172e439a
