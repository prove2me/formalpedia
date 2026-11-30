-- Prove2me | Theorems.hex_1f.hex_28.Thm_P2M_GroundTheory_Heights__Heights_PtsPosDens_isSectionOn_ofWeight_one_21016dfaea94
-- name    : P2M_GroundTheory_Heights__Heights_PtsPosDens_isSectionOn_ofWeight_one_21016dfaea94
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T04:43:51.605748+00:00
-- url     : https://prove2.me/theorems/1f28a72d-991d-48e7-8ad4-854e07d61b43
-- title:
--   P2 M Ground Theory Heights  Heights Pts Pos Dens is Section On of Weight one 21016dfaea94: P2 M Ground Theory Heights  Heights Pts Pos Dens is Section On of Weight one 21016dfaea94
-- statement:
--   The P2 M Ground Theory Heights  Heights Pts Pos Dens is Section On of Weight one 21016dfaea94 construction uses the P2 M Ground Theory Heights  Heights Pts Pos Dens is Section On of Weight one 21016dfaea94 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PtsPosDensMeasurable.lean#L26-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PtsPosDensMeasurable.lean#L26-L33

import Mathlib
import Definitions.hex_16.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StPtsPosDensIntegrable
import Definitions.hex_fb.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PtsSumMeasurableA
import Definitions.hex_5c.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_NoCommonComponentCoordinatesPlane
import Definitions.hex_2e.hex_ea.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PtsPosDensMeasurable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.ChartRestriction.G.Geo InnerProductSpace Laplacian
open GroundTheory.Heights₂.Heights.PtsPosDens
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_PtsPosDens_isSectionOn_ofWeight_one_21016dfaea94 {P : Ideal (MRing ι)} {d : ℕ} (hP : IsArithVar P d)
    {g : ((Σ k, ι k) → ℂ) → ℝ} (hg : IsDegZeroSmooth g) :
    IsSectionOn P (HermLine.ofWeight g hg.2) 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«PtsPosDens».«isSectionOn_ofWeight_one» := P2M_GroundTheory_Heights__Heights_PtsPosDens_isSectionOn_ofWeight_one_21016dfaea94
