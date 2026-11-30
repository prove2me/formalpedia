-- Prove2me | Theorems.hex_0e.hex_80.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_cycEval_congr_support_91fd1ac27180
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_cycEval_congr_support_91fd1ac27180
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:23:49.754336+00:00
-- url     : https://prove2.me/theorems/0e801504-d143-410c-a5f8-5970234680d4
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR cyc Eval congr support 91fd1ac27180: P2 M Ground Theory Heights  Heights Numbers DVR cyc Eval congr support 91fd1ac27180
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR cyc Eval congr support 91fd1ac27180 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR cyc Eval congr support 91fd1ac27180 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PPairNumSectionCut.lean#L15-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PPairNumSectionCut.lean#L15-L21

import Mathlib
import Definitions.hex_54.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPairNumberExpansionIndependence
import Definitions.hex_48.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPairNumSectionCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
noncomputable section
variable {K : Type*} {ι : K → Type*} {R : Type*} [CommRing R]

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_cycEval_congr_support_91fd1ac27180 {n n' Z : Ideal (MRing ι R) → ℤ} (h : ∀ W, Z W ≠ 0 → n W = n' W) :
    cycEval n Z = cycEval n' Z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«cycEval_congr_support» := P2M_GroundTheory_Heights__Heights_NumbersDVR_cycEval_congr_support_91fd1ac27180
