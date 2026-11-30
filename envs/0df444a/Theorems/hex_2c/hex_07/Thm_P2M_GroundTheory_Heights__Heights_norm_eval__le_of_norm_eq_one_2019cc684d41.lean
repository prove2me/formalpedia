-- Prove2me | Theorems.hex_2c.hex_07.Thm_P2M_GroundTheory_Heights__Heights_norm_eval__le_of_norm_eq_one_2019cc684d41
-- name    : P2M_GroundTheory_Heights__Heights_norm_eval__le_of_norm_eq_one_2019cc684d41
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T22:52:40.455162+00:00
-- url     : https://prove2.me/theorems/2c079eba-3fca-46da-b35c-5cb6e3eaa3d3
-- title:
--   P2 M Ground Theory Heights  Heights norm eval  le of norm eq one 2019cc684d41: P2 M Ground Theory Heights  Heights norm eval  le of norm eq one 2019cc684d41
-- statement:
--   The P2 M Ground Theory Heights  Heights norm eval  le of norm eq one 2019cc684d41 construction uses the P2 M Ground Theory Heights  Heights norm eval  le of norm eq one 2019cc684d41 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightsOfSets/DenseIntegral.lean#L48-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightsOfSets/DenseIntegral.lean#L48-L56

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

theorem P2M_GroundTheory_Heights__Heights_norm_eval__le_of_norm_eq_one_2019cc684d41 {s : ℕ} (q : MvPolynomial (Fin s) ℚ) (z : Fin s → ℂ)
    (hz : ∀ j, ‖z j‖ = 1) :
    ‖eval₂ (algebraMap ℚ ℂ) z q‖ ≤ ∑ μ ∈ q.support, |((q.coeff μ : ℚ) : ℝ)| := by sorry

alias «GroundTheory».«Heights₂».«Heights».«norm_eval₂_le_of_norm_eq_one» := P2M_GroundTheory_Heights__Heights_norm_eval__le_of_norm_eq_one_2019cc684d41
