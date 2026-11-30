-- Prove2me | Theorems.hex_2b.hex_96.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullFSExtension_leviForm_congr_10ad92c8c0f9
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullFSExtension_leviForm_congr_10ad92c8c0f9
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T12:04:30.589036+00:00
-- url     : https://prove2.me/theorems/2b966447-3f86-44d0-8040-27e7d8b96cc7
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Pull FSExtension levi Form congr 10ad92c8c0f9: P2 M Ground Theory Heights  Heights Hilbert Samuel Pull FSExtension levi Form congr 10ad92c8c0f9
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Pull FSExtension levi Form congr 10ad92c8c0f9 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Pull FSExtension levi Form congr 10ad92c8c0f9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPullFSExtension.lean#L43-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPullFSExtension.lean#L43-L49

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullFSExtension_leviForm_congr_10ad92c8c0f9 {E : Type} [Fintype E] {φ ψ : (E → ℂ) → ℝ} {z : E → ℂ} (h : φ =ᶠ[𝓝 z] ψ)
    (w : E → ℂ) : leviForm φ z w = leviForm ψ z w := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PullFSExtension».«leviForm_congr» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PullFSExtension_leviForm_congr_10ad92c8c0f9
