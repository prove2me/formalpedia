-- Prove2me | Theorems.hex_2c.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMeasure_eval_smul_homogC_37a93c12e628
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMeasure_eval_smul_homogC_37a93c12e628
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:10:17.330763+00:00
-- url     : https://prove2.me/theorems/2cbc36b0-4df2-5908-a474-15e51f4f2277
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Measure eval smul homog C 37a93c12e628: P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Measure eval smul homog C 37a93c12
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Measure eval smul homog C 37a93c12e628 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Measure eval smul homog C 37a93c12e628 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockMeasure.lean#L34-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockMeasure.lean#L34-L45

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
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMeasure_eval_smul_homogC_37a93c12e628 (g : MvPolynomial (Σ k, ι k) ℂ) (d : K → ℕ) (hg : IsMultiHomog g d) (c : K → ℂ)
    (z : (Σ k, ι k) → ℂ) :
    eval (fun p => c p.1 * z p) g = (∏ k, c k ^ d k) * eval z g := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PowerBlockMeasure».«eval_smul_homogC» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMeasure_eval_smul_homogC_37a93c12e628
