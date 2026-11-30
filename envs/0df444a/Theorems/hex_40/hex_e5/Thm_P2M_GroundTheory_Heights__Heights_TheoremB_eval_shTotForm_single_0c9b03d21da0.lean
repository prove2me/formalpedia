-- Prove2me | Theorems.hex_40.hex_e5.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_eval_shTotForm_single_0c9b03d21da0
-- name    : P2M_GroundTheory_Heights__Heights_TheoremB_eval_shTotForm_single_0c9b03d21da0
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:54:24.551066+00:00
-- url     : https://prove2.me/theorems/40e550c2-4966-454c-88a8-43d2a31b173f
-- title:
--   P2 M Ground Theory Heights  Heights Theorem B eval sh Tot Form single 0c9b03d21da0: P2 M Ground Theory Heights  Heights Theorem B eval sh Tot Form single 0c9b03d21da0
-- statement:
--   The P2 M Ground Theory Heights  Heights Theorem B eval sh Tot Form single 0c9b03d21da0 construction uses the P2 M Ground Theory Heights  Heights Theorem B eval sh Tot Form single 0c9b03d21da0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/PShTotIndependent.lean#L24-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/MultinomialWeights/PShTotIndependent.lean#L24-L32

import Mathlib
import Definitions.hex_b5.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_StatementsEnd
import Definitions.hex_08.hex_c5.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PShTotIndependent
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.TheoremB
open MvPolynomial Finset
variable (d : IndexData)

theorem P2M_GroundTheory_Heights__Heights_TheoremB_eval_shTotForm_single_0c9b03d21da0 (a b : Fin d.f → ℚ) (τ : Fin d.f) (i : Fin d.N) :
    eval (fun p => if p = (τ, i) then (1 : ℚ) else 0) (shTotForm d a b) =
      (if i.val < d.j then a τ else 0) + b τ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«TheoremB».«eval_shTotForm_single» := P2M_GroundTheory_Heights__Heights_TheoremB_eval_shTotForm_single_0c9b03d21da0
