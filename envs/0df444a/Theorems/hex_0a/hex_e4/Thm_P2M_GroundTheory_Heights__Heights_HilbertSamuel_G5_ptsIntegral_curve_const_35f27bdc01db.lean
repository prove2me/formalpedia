-- Prove2me | Theorems.hex_0a.hex_e4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_G5_ptsIntegral_curve_const_35f27bdc01db
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_G5_ptsIntegral_curve_const_35f27bdc01db
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:46:24.181433+00:00
-- url     : https://prove2.me/theorems/0ae4a6d0-f2ce-4573-ad48-1f655c444362
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel G5 pts Integral curve const 35f27bdc01db: P2 M Ground Theory Heights  Heights Hilbert Samuel G5 pts Integral curve const 35f27bdc01db
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel G5 pts Integral curve const 35f27bdc01db construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel G5 pts Integral curve const 35f27bdc01db property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PtsIntegralCurveConst.lean#L14-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PtsIntegralCurveConst.lean#L14-L25

import Mathlib
import Definitions.hex_b1.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_WhittakerFunctional
import Definitions.hex_f4.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_PPtsIntegralPoints
import Definitions.hex_80.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PtsIntegralCurveConst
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
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 Filter Topology
noncomputable section
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_G5_ptsIntegral_curve_const_35f27bdc01db (W : Ideal (MRing ι)) (hW1 : IsArithVar W 1)
    (hfin : Finite (GroundTheory.Heights₂.Heights.projPts W)) (c : ℝ) :
    ptsIntegral W (pot (![] : Fin 0 → ReciprocityTheory.ChartRestriction.G.Geo.HermLine ι)) (fun _ => c) = c * degC W := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«G5».«ptsIntegral_curve_const» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_G5_ptsIntegral_curve_const_35f27bdc01db
