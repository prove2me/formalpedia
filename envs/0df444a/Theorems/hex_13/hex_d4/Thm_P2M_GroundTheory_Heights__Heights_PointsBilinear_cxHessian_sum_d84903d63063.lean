-- Prove2me | Theorems.hex_13.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_PointsBilinear_cxHessian_sum_d84903d63063
-- name    : P2M_GroundTheory_Heights__Heights_PointsBilinear_cxHessian_sum_d84903d63063
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T04:16:55.166742+00:00
-- url     : https://prove2.me/theorems/13d4c1cf-abff-427b-a57b-af1d54f815b1
-- title:
--   P2 M Ground Theory Heights  Heights Points Bilinear cx Hessian sum d84903d63063: P2 M Ground Theory Heights  Heights Points Bilinear cx Hessian sum d84903d63063
-- statement:
--   The P2 M Ground Theory Heights  Heights Points Bilinear cx Hessian sum d84903d63063 construction uses the P2 M Ground Theory Heights  Heights Points Bilinear cx Hessian sum d84903d63063 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PPtsBilinear.lean#L31-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PPtsBilinear.lean#L31-L47

import Mathlib
import Definitions.hex_d4.hex_f3.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_MdiscSt
import Definitions.hex_d5.hex_33.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_CasChainA
import Definitions.hex_99.hex_6b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSheet
import Definitions.hex_19.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StPtsBilinear
import Definitions.hex_7d.hex_59.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PtsIntegrable
import Definitions.hex_3e.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PPtsBilinear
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
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.ChartRestriction.G.Geo
open scoped ContDiff
open GroundTheory.Heights₂.Heights.PointsBilinear
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_PointsBilinear_cxHessian_sum_d84903d63063 {D : ℕ} {T : Type} [Fintype T] (f : T → (Fin D → ℂ) → ℝ) {y : Fin D → ℂ}
    (hf : ∀ t, ∀ᶠ y' in 𝓝 y, ContDiffAt ℝ 2 (f t) y') :
    cxHessian (fun y' => ∑ t, f t y') y = ∑ t, cxHessian (f t) y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«PointsBilinear».«cxHessian_sum» := P2M_GroundTheory_Heights__Heights_PointsBilinear_cxHessian_sum_d84903d63063
