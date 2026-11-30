-- Prove2me | Theorems.hex_1d.hex_7b.Thm_P2M_GroundTheory_Heights__Heights_ForSecondHalf_FSSmallFinite_fsScaled_h_eq_f0a4dfc9ed62
-- name    : P2M_GroundTheory_Heights__Heights_ForSecondHalf_FSSmallFinite_fsScaled_h_eq_f0a4dfc9ed62
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:09:32.392154+00:00
-- url     : https://prove2.me/theorems/1d7b500f-9e77-5c21-a444-d10ea89ecef1
-- title:
--   P2 M Ground Theory Heights  Heights For Second Half FSSmall Finite fs Scaled h eq f0a4dfc9ed62: P2 M Ground Theory Heights  Heights For Second Half FSSmall Finite fs Scaled h eq f0a4dfc9ed62
-- statement:
--   The P2 M Ground Theory Heights  Heights For Second Half FSSmall Finite fs Scaled h eq f0a4dfc9ed62 construction uses the P2 M Ground Theory Heights  Heights For Second Half FSSmall Finite fs Scaled h eq f0a4dfc9ed62 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/SemipositiveHeights/PFSSmallFinite.lean#L44-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/SemipositiveHeights/PFSSmallFinite.lean#L44-L46

import Mathlib
import Definitions.hex_72.hex_f5.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_StFSSmallFinite
import Definitions.hex_99.hex_16.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_StSmallFormsFinite
import Definitions.hex_e7.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_FSScaled
import Definitions.hex_ff.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PConductor
import Definitions.hex_5a.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSecEq
import Definitions.hex_fb.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_PFSSmallFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ForSecondHalf
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry GroundTheory.Heights₂.Heights.HilbertSamuel MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.ForSecondHalf.FSSmallFinite
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_ForSecondHalf_FSSmallFinite_fsScaled_h_eq_f0a4dfc9ed62 (C : ℝ) (z : (Σ κ, ι κ) → ℂ) :
    (fsScaled ι C).h z = Real.exp (Real.log C) * (fsH ι).h z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«ForSecondHalf».«FSSmallFinite».«fsScaled_h_eq» := P2M_GroundTheory_Heights__Heights_ForSecondHalf_FSSmallFinite_fsScaled_h_eq_f0a4dfc9ed62
