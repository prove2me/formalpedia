-- Prove2me | Theorems.hex_2a.hex_e6.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_BoundedRegularisationSetting_eventually_chartLevi_11e8e947718b
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_BoundedRegularisationSetting_eventually_chartLevi_11e8e947718b
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T12:38:43.693217+00:00
-- url     : https://prove2.me/theorems/2ae604c9-cd17-5190-890e-7bd78575fa53
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Bounded Regularisation Setting eventually chart Levi 11e8e947718b: P2 M Ground Theory Heights  Heights Lower Bound Free Bounded Regularisation Sett
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Bounded Regularisation Setting eventually chart Levi 11e8e947718b construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Bounded Regularisation Setting eventually chart Levi 11e8e947718b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/BRegWeightLevi.lean#L32-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/StabilizerCovolume/BRegWeightLevi.lean#L32-L40

import Mathlib
import Definitions.hex_7c.hex_5b.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_CpRegPhRegOfNonneg
import Definitions.hex_14.hex_05.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PBoundedGlue
import Definitions.hex_81.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_BRegWeightLevi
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open Filter Topology Metric ReciprocityTheory.ChartRestriction.G.Geo
open ReciprocityTheory.AnForm (levi)
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {P : Ideal (MRing ι)} {d : ℕ} {M : CxModel P d} {Xo : Set ((Σ k, ι k) → ℂ)} {a : K → ℤ}
  {w : ((Σ k, ι k) → ℂ) → ℝ}

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_BoundedRegularisationSetting_eventually_chartLevi_11e8e947718b (S : BoundedRegularisationSetting M Xo a w) (hS : S.IsTied) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), M.atlas.Smooth (S.bregWeight t) ∧
      ∀ k : Fin S.B.N, ∀ x ∈ S.B.mid k, ∀ v : Fin d → ℂ,
        -(4 * S.Cη * S.e1 t) * ‖v‖ ^ 2 ≤
          levi (S.B.chartFun (S.bregWeight t) k) (S.B.chart k x) v := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«BoundedRegularisationSetting».«eventually_chartLevi» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_BoundedRegularisationSetting_eventually_chartLevi_11e8e947718b
