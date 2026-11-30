-- Prove2me | Theorems.hex_31.hex_26.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_fderiv_fderiv_comp_holo_apply_b0c0455c3ab7
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_fderiv_fderiv_comp_holo_apply_b0c0455c3ab7
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T21:08:54.32469+00:00
-- url     : https://prove2.me/theorems/31264ccf-6616-5c89-8464-ca09d745cffb
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free fderiv fderiv comp holo apply b0c0455c3ab7: P2 M Ground Theory Heights  Heights Lower Bound Free fderiv fderiv comp holo apply b0c0455c3ab7
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free fderiv fderiv comp holo apply b0c0455c3ab7 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free fderiv fderiv comp holo apply b0c0455c3ab7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PLaplacianHoloComp.lean#L11-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PLaplacianHoloComp.lean#L11-L51

import Mathlib
import Definitions.hex_66.hex_42.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StatementsLaplacianHoloComp
import Definitions.hex_98.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PLaplacianHoloComp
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
open InnerProductSpace Laplacian Filter Topology

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_fderiv_fderiv_comp_holo_apply_b0c0455c3ab7 (φ : ℂ → ℝ) (T : ℂ → ℂ) (t : ℂ)
    (hφ : ContDiffAt ℝ 2 φ (T t)) (hT : AnalyticAt ℂ T t) (v : ℂ) :
    fderiv ℝ (fderiv ℝ (φ ∘ T)) t v v =
      fderiv ℝ (fderiv ℝ φ) (T t) (deriv T t * v) (deriv T t * v) +
        fderiv ℝ φ (T t) (deriv (deriv T) t * v * v) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«fderiv_fderiv_comp_holo_apply» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_fderiv_fderiv_comp_holo_apply_b0c0455c3ab7
