-- Prove2me | Theorems.hex_34.hex_a3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_homog_sub_3042eb691d20
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_homog_sub_3042eb691d20
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:58:02.512136+00:00
-- url     : https://prove2.me/theorems/34a32d9d-6714-5674-a9e9-fd001eb2d1f7
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Metric homog sub 3042eb691d20: P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Metric homog sub 3042eb691d20
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Metric homog sub 3042eb691d20 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Metric homog sub 3042eb691d20 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockMetric.lean#L35-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockMetric.lean#L35-L38

import Mathlib
import Definitions.hex_61.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionNormSqExtension
import Definitions.hex_88.hex_09.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPowerBlockMetric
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
open scoped Topology
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.PowerBlockMetric
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_homog_sub_3042eb691d20 {f g : MRing ι} {a : K → ℕ} (hf : IsMultiHomog f a) (hg : IsMultiHomog g a) :
    IsMultiHomog (f - g) a := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PowerBlockMetric».«homog_sub» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockMetric_homog_sub_3042eb691d20
