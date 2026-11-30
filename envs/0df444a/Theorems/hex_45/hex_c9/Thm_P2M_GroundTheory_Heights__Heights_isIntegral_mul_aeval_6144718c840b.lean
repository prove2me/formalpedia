-- Prove2me | Theorems.hex_45.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_isIntegral_mul_aeval_6144718c840b
-- name    : P2M_GroundTheory_Heights__Heights_isIntegral_mul_aeval_6144718c840b
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T22:52:45.779447+00:00
-- url     : https://prove2.me/theorems/45c958c2-bccb-45c5-b43c-6940c315b7ef
-- title:
--   P2 M Ground Theory Heights  Heights is Integral mul aeval 6144718c840b: P2 M Ground Theory Heights  Heights is Integral mul aeval 6144718c840b
-- statement:
--   The P2 M Ground Theory Heights  Heights is Integral mul aeval 6144718c840b construction uses the P2 M Ground Theory Heights  Heights is Integral mul aeval 6144718c840b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightsOfSets/DenseIntegral.lean#L79-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightsOfSets/DenseIntegral.lean#L79-L93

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

theorem P2M_GroundTheory_Heights__Heights_isIntegral_mul_aeval_6144718c840b {s : ℕ} {y : Fin s → AlgebraicClosure ℚ}
    (hy : ∀ j, IsIntegral ℤ (y j)) {d : ℕ} {q : MvPolynomial (Fin s) ℚ} (hq : ClearsDen d q) :
    IsIntegral ℤ ((d : AlgebraicClosure ℚ) * aeval y q) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«isIntegral_mul_aeval» := P2M_GroundTheory_Heights__Heights_isIntegral_mul_aeval_6144718c840b
