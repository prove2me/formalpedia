-- Prove2me | Theorems.hex_36.hex_fe.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResChiSymMeasure_measurable_conjPt_4d8fac23be49
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResChiSymMeasure_measurable_conjPt_4d8fac23be49
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:25:22.260507+00:00
-- url     : https://prove2.me/theorems/36fe9f39-d0c8-57ed-8619-16abfb1c16a9
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Res Chi Sym Measure measurable conj Pt 4d8fac23be49: P2 M Ground Theory Heights  Heights Hilbert Samuel Res Chi Sym Measure measurable conj Pt 4d8fac
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Res Chi Sym Measure measurable conj Pt 4d8fac23be49 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Res Chi Sym Measure measurable conj Pt 4d8fac23be49 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PResChiSymMeasure.lean#L80-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PResChiSymMeasure.lean#L80-L81

import Mathlib
import Definitions.hex_06.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_MeasurableResPtHsmProjLine
import Definitions.hex_06.hex_38.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PResChiSymMeasure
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M MeasureTheory
open scoped ComplexConjugate
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ResChiSymMeasure
variable {κ : Type} [Fintype κ]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResChiSymMeasure_measurable_conjPt_4d8fac23be49 : Measurable (conjPt : (Ix κ → ℂ) → Ix κ → ℂ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ResChiSymMeasure».«measurable_conjPt» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResChiSymMeasure_measurable_conjPt_4d8fac23be49
