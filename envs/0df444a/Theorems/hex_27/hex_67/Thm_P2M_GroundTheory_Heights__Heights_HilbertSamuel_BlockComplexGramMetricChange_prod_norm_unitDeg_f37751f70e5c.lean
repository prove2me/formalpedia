-- Prove2me | Theorems.hex_27.hex_67.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockComplexGramMetricChange_prod_norm_unitDeg_f37751f70e5c
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockComplexGramMetricChange_prod_norm_unitDeg_f37751f70e5c
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T12:03:38.675261+00:00
-- url     : https://prove2.me/theorems/2767d23a-6ce2-5ea2-9230-f7d471a5a2e3
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Complex Gram Metric Change prod norm unit Deg f37751f70e5c: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Complex Gram Metric Change
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Complex Gram Metric Change prod norm unit Deg f37751f70e5c construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Complex Gram Metric Change prod norm unit Deg f37751f70e5c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockComplexGramMetricChange.lean#L43-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockComplexGramMetricChange.lean#L43-L45

import Mathlib
import Definitions.hex_0e.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockComplexGramMetricChange
import Definitions.hex_51.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockResolutionMetricPair
import Definitions.hex_5c.hex_30.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockResolutionFormsIndependent
import Definitions.hex_da.hex_36.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockResolutionDegree
import Definitions.hex_0b.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockComplexGramMetricChange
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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockComplexGramMetricChange_prod_norm_unitDeg_f37751f70e5c (c : K → ℂ) (k₀ : K) : ∏ k, ‖c k‖ ^ unitDeg k₀ k = ‖c k₀‖ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockComplexGramMetricChange».«prod_norm_unitDeg» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockComplexGramMetricChange_prod_norm_unitDeg_f37751f70e5c
