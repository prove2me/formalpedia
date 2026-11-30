-- Prove2me | Theorems.hex_42.hex_1f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMeasure_dV_pos_of_isOpen_fa159993cc39
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMeasure_dV_pos_of_isOpen_fa159993cc39
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T12:09:59.265485+00:00
-- url     : https://prove2.me/theorems/421fe709-1bc0-5d28-99dd-1d51377d2615
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Measure d V pos of is Open fa159993cc39: P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Measure d V pos of is Open fa1599
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Measure d V pos of is Open fa159993cc39 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Measure d V pos of is Open fa159993cc39 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockMeasure.lean#L170-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockMeasure.lean#L170-L197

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMeasure_dV_pos_of_isOpen_fa159993cc39 (R : AnRes P J e) [MeasurableSpace R.X] [BorelSpace R.X] {dV : Measure R.X}
    (hV : IsSmoothVolume R.A dV) {S : Set R.X} (hS : IsOpen S) (hne : S.Nonempty) : 0 < dV S := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PowerBlockMeasure».«dV_pos_of_isOpen» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMeasure_dV_pos_of_isOpen_fa159993cc39
