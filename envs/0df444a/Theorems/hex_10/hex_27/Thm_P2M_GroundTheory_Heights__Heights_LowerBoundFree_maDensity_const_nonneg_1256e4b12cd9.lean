-- Prove2me | Theorems.hex_10.hex_27.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_maDensity_const_nonneg_1256e4b12cd9
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_maDensity_const_nonneg_1256e4b12cd9
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:39:26.44813+00:00
-- url     : https://prove2.me/theorems/1027e8b6-fa7b-5a55-8689-d2d0a09f9827
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free ma Density const nonneg 1256e4b12cd9: P2 M Ground Theory Heights  Heights Lower Bound Free ma Density const nonneg 1256e4b12cd9
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free ma Density const nonneg 1256e4b12cd9 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free ma Density const nonneg 1256e4b12cd9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PMuHomDensityNonneg.lean#L11-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PMuHomDensityNonneg.lean#L11-L21

import Mathlib
import Definitions.hex_15.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsMuHomDensityNonneg
import Definitions.hex_e6.hex_81.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsMuSheetLeviNonneg
import Definitions.hex_f2.hex_22.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ComplexHessianTransposeIsHermitian
import Definitions.hex_60.hex_75.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PMuHomDensityNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo Filter Topology

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_maDensity_const_nonneg_1256e4b12cd9 {D : ℕ} {φ : (Fin D → ℂ) → ℝ} {y : Fin D → ℂ} (hφ : ContDiffAt ℝ 2 φ y)
    (hL : ∀ v, 0 ≤ leviForm φ y v) : 0 ≤ maDensity (fun _ : Fin D => φ) y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«maDensity_const_nonneg» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_maDensity_const_nonneg_1256e4b12cd9
