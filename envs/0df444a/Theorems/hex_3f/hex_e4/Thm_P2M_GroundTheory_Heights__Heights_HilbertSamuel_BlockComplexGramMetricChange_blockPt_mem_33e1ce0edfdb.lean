-- Prove2me | Theorems.hex_3f.hex_e4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockComplexGramMetricChange_blockPt_mem_33e1ce0edfdb
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockComplexGramMetricChange_blockPt_mem_33e1ce0edfdb
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:04:12.534748+00:00
-- url     : https://prove2.me/theorems/3fe49c4e-2ccd-501a-8a37-187959277eef
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Complex Gram Metric Change block Pt mem 33e1ce0edfdb: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Complex Gram Metric Change block
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Complex Gram Metric Change block Pt mem 33e1ce0edfdb construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Complex Gram Metric Change block Pt mem 33e1ce0edfdb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockComplexGramMetricChange.lean#L51-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockComplexGramMetricChange.lean#L51-L52

import Mathlib
import Definitions.hex_0e.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockComplexGramMetricChange
import Definitions.hex_51.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockResolutionMetricPair
import Definitions.hex_5c.hex_30.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockResolutionFormsIndependent
import Definitions.hex_da.hex_36.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockResolutionDegree
import Definitions.hex_0b.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockComplexGramMetricChange
import Theorems.hex_39.hex_d0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SupBoundCount_blockPt_mem_f2a69c99b67e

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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M ReciprocityTheory.GeometryOfNumbersTheory MeasureTheory Filter
  Asymptotics
open scoped ComplexConjugate Topology
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.BlockComplexGramMetricChange
variable {D : ℕ} {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {Ω : Type} [Field Ω] [CharZero Ω]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockComplexGramMetricChange_blockPt_mem_33e1ce0edfdb (d : HSMBlockDatum D K ι Ω) (y : d.R.X) : ∀ k, ∃ i, blockPt d y ⟨k, i⟩ ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockComplexGramMetricChange».«blockPt_mem» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockComplexGramMetricChange_blockPt_mem_33e1ce0edfdb
