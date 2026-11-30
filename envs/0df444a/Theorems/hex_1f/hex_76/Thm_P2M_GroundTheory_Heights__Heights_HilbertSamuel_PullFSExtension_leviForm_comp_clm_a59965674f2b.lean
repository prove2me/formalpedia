-- Prove2me | Theorems.hex_1f.hex_76.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullFSExtension_leviForm_comp_clm_a59965674f2b
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullFSExtension_leviForm_comp_clm_a59965674f2b
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T12:02:39.110947+00:00
-- url     : https://prove2.me/theorems/1f76e5d0-ef13-5be4-b888-b92bc9634095
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Pull FSExtension levi Form comp clm a59965674f2b: P2 M Ground Theory Heights  Heights Hilbert Samuel Pull FSExtension levi Form comp clm a59965674f2b
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Pull FSExtension levi Form comp clm a59965674f2b construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Pull FSExtension levi Form comp clm a59965674f2b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPullFSExtension.lean#L16-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPullFSExtension.lean#L16-L41

import Mathlib
import Definitions.hex_f0.hex_f3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPullFSExtension
import Definitions.hex_68.hex_75.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsProjFrameBasePtFree
import Definitions.hex_67.hex_f2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CNormSt
import Definitions.hex_af.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPullFSExtension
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I4 ProjLine
open scoped Topology
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.PullFSExtension

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullFSExtension_leviForm_comp_clm_a59965674f2b {E F : Type} [Fintype E] [Fintype F] (L : (E → ℂ) →L[ℂ] (F → ℂ))
    (φ : (F → ℂ) → ℝ) (z w : E → ℂ) (hφ : ContDiffAt ℝ 2 φ (L z)) :
    leviForm (fun y => φ (L y)) z w = leviForm φ (L z) (L w) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PullFSExtension».«leviForm_comp_clm» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullFSExtension_leviForm_comp_clm_a59965674f2b
