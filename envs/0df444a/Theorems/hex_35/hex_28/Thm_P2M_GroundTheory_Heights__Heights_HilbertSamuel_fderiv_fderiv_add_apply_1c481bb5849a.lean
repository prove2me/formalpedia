-- Prove2me | Theorems.hex_35.hex_28.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_fderiv_fderiv_add_apply_1c481bb5849a
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_fderiv_fderiv_add_apply_1c481bb5849a
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:48:46.847635+00:00
-- url     : https://prove2.me/theorems/3528ed87-4cba-5b62-a15b-28254dd44e8d
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel fderiv fderiv add apply 1c481bb5849a: P2 M Ground Theory Heights  Heights Hilbert Samuel fderiv fderiv add apply 1c481bb5849a
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel fderiv fderiv add apply 1c481bb5849a construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel fderiv fderiv add apply 1c481bb5849a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLeviLogFlat.lean#L13-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PLeviLogFlat.lean#L13-L28

import Mathlib
import Definitions.hex_08.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionNormSqLevi
import Definitions.hex_5a.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLeviLogFlat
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
open ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
noncomputable section
variable {J : Type} [Fintype J]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_fderiv_fderiv_add_apply_1c481bb5849a {f g : (J → ℂ) → ℝ} {z : J → ℂ} (hf : ContDiffAt ℝ 2 f z)
    (hg : ContDiffAt ℝ 2 g z) (v : J → ℂ) :
    fderiv ℝ (fderiv ℝ (fun y => f y + g y)) z v v =
      fderiv ℝ (fderiv ℝ f) z v v + fderiv ℝ (fderiv ℝ g) z v v := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«fderiv_fderiv_add_apply» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_fderiv_fderiv_add_apply_1c481bb5849a
