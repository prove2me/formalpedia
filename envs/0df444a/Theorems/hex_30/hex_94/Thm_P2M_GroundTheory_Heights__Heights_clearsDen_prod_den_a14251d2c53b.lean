-- Prove2me | Theorems.hex_30.hex_94.Thm_P2M_GroundTheory_Heights__Heights_clearsDen_prod_den_a14251d2c53b
-- name    : P2M_GroundTheory_Heights__Heights_clearsDen_prod_den_a14251d2c53b
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:55:33.596257+00:00
-- url     : https://prove2.me/theorems/30940b5f-d740-55eb-8397-5e76b33f29e6
-- title:
--   P2 M Ground Theory Heights  Heights clears Den prod den a14251d2c53b: P2 M Ground Theory Heights  Heights clears Den prod den a14251d2c53b
-- statement:
--   The P2 M Ground Theory Heights  Heights clears Den prod den a14251d2c53b construction uses the P2 M Ground Theory Heights  Heights clears Den prod den a14251d2c53b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightsOfSets/DenseIntegral.lean#L61-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightsOfSets/DenseIntegral.lean#L61-L71

import Mathlib
import Definitions.hex_d1.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_DenseIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_clearsDen_prod_den_a14251d2c53b {s : ℕ} (q : MvPolynomial (Fin s) ℚ) :
    ClearsDen (∏ μ ∈ q.support, (q.coeff μ).den) q := by sorry

alias «GroundTheory».«Heights₂».«Heights».«clearsDen_prod_den» := P2M_GroundTheory_Heights__Heights_clearsDen_prod_den_a14251d2c53b
