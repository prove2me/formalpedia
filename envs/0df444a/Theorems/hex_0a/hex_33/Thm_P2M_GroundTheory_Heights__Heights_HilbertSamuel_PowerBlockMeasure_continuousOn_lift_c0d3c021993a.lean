-- Prove2me | Theorems.hex_0a.hex_33.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMeasure_continuousOn_lift_c0d3c021993a
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMeasure_continuousOn_lift_c0d3c021993a
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T12:09:45.289667+00:00
-- url     : https://prove2.me/theorems/0a339b1b-acf6-5b48-a4c0-77f904c80141
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Measure continuous On lift c0d3c021993a: P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Measure continuous On lift c0d3c0
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Measure continuous On lift c0d3c021993a construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Measure continuous On lift c0d3c021993a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockMeasure.lean#L119-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockMeasure.lean#L119-L128

import Mathlib
import Definitions.hex_fb.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPowerBlockMeasure
import Definitions.hex_5f.hex_38.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPowerBlockPointNorm
import Definitions.hex_0e.hex_dd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPowerBlockOldPartSurj
import Definitions.hex_13.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPrimeZariskiDense
import Definitions.hex_7b.hex_8e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPowerBlockMeasure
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory
open scoped ENNReal
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.PowerBlockMeasure
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {P J : Ideal (MRing ι)} {e : ℕ}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMeasure_continuousOn_lift_c0d3c021993a (R : AnRes P J e) (x₀ : R.X) : ContinuousOn (R.lift x₀) (R.U x₀) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PowerBlockMeasure».«continuousOn_lift» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMeasure_continuousOn_lift_c0d3c021993a
