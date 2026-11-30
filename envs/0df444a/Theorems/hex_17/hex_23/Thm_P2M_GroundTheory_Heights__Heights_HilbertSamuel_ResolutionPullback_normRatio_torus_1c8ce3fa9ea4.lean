-- Prove2me | Theorems.hex_17.hex_23.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionPullback_normRatio_torus_1c8ce3fa9ea4
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionPullback_normRatio_torus_1c8ce3fa9ea4
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:25:25.500415+00:00
-- url     : https://prove2.me/theorems/17236b96-a578-5fea-93e8-642027d510bb
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Pullback norm Ratio torus 1c8ce3fa9ea4: P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Pullback norm Ratio torus 1c8ce3fa9e
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Pullback norm Ratio torus 1c8ce3fa9ea4 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Pullback norm Ratio torus 1c8ce3fa9ea4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PResolutionPullback.lean#L102-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PResolutionPullback.lean#L102-L108

import Mathlib
import Definitions.hex_31.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResolutionPullback
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_6d.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ADensStC
import Definitions.hex_b6.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PResolutionPullback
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M MeasureTheory Filter
  Topology Set
open scoped ContDiff ENNReal
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.ResolutionPullback
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionPullback_normRatio_torus_1c8ce3fa9ea4 {f : MRing ι} {k₀ : K} {n : ℕ} (hf : IsMultiHomog f (blockDeg k₀ n)) (A : HermLine ι)
    (hA : A.a = unitDeg k₀) {z z' : (Σ k, ι k) → ℂ} (h : SameOrbit z z') :
    ‖eval z (map (Int.castRingHom ℂ) f)‖ / A.h z ^ n = ‖eval z' (map (Int.castRingHom ℂ) f)‖ / A.h z' ^ n := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ResolutionPullback».«normRatio_torus» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionPullback_normRatio_torus_1c8ce3fa9ea4
