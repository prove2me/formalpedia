-- Prove2me | Theorems.hex_0e.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionSupBound_eval_smul_homog_a5c5682eaca8
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionSupBound_eval_smul_homog_a5c5682eaca8
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:27:20.375141+00:00
-- url     : https://prove2.me/theorems/0e306a15-beb9-4957-8306-f54d7214cb94
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Sup Bound eval smul homog a5c5682eaca8: P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Sup Bound eval smul homog a5c5682eac
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Sup Bound eval smul homog a5c5682eaca8 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Sup Bound eval smul homog a5c5682eaca8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PResolutionSupBound.lean#L14-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PResolutionSupBound.lean#L14-L25

import Mathlib
import Definitions.hex_c5.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResolutionImageSup
import Definitions.hex_a0.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNonvanishingDense
import Definitions.hex_30.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PResolutionSupBound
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory Filter Topology
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ResolutionSupBound

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionSupBound_eval_smul_homog_a5c5682eaca8 {ι : Type*} {f : MvPolynomial ι ℂ} {n : ℕ} (hf : f.IsHomogeneous n) (c : ℂ)
    (z : ι → ℂ) : eval (c • z) f = c ^ n * eval z f := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ResolutionSupBound».«eval_smul_homog» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionSupBound_eval_smul_homog_a5c5682eaca8
