-- Prove2me | Theorems.hex_22.hex_c0.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_latticePacking_hypotheses_integers_bb7cbb0aa123
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_latticePacking_hypotheses_integers_bb7cbb0aa123
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T08:00:44.796171+00:00
-- url     : https://prove2.me/theorems/22c0419a-855b-5597-b81d-517c4bc5ed25
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close lattice Packing hypotheses integers bb7cbb0aa123: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close latt
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close lattice Packing hypotheses integers bb7cbb0aa123 construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Close lattice Packing hypotheses integers bb7cbb0aa123 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/WeightedHomogeneous/SectionInjectivityHypothesesProjectiveLine.lean#L716-L725
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/WeightedHomogeneous/SectionInjectivityHypothesesProjectiveLine.lean#L716-L725

import Mathlib
import Definitions.hex_9a.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_Points
import Definitions.hex_19.hex_a0.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_Slopes
import Definitions.hex_65.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_Objects
import Definitions.hex_0e.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ArithmeticHilbertSamuelLowerBound
import Definitions.hex_b5.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_SectionInjectivityHypothesesProjectiveLine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
open MvPolynomial
open scoped ContDiff
open ReciprocityTheory.ChartRestriction.G.Geo (chartRingZ mCoordIdeal chartLat chartLatNm secM mcPts IsArithVar)
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
open AddBlockData

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_latticePacking_hypotheses_integers_bb7cbb0aa123 :
    (0 : ℝ) ≤ 0 ∧ (∀ x y : ℤ, |((x + y : ℤ) : ℝ)| ≤ |(x : ℝ)| + |(y : ℝ)|) ∧
      (∀ k x : ℤ, |((k • x : ℤ) : ℝ)| = |(k : ℝ)| * |(x : ℝ)|) ∧
      ∀ x : ℤ, x ≠ 0 → Real.exp (-0) ≤ |(x : ℝ)| := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«Close».«latticePacking_hypotheses_integers» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_latticePacking_hypotheses_integers_bb7cbb0aa123
