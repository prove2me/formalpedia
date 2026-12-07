-- Prove2me | Theorems.hex_26.hex_d7.Thm_P2M_GroundTheory_Heights__Theta_QuadraticFieldArithmetic_exists_im_ne_zero_242f8dc2ab26
-- name    : P2M_GroundTheory_Heights__Theta_QuadraticFieldArithmetic_exists_im_ne_zero_242f8dc2ab26
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:38:48.693034+00:00
-- url     : https://prove2.me/theorems/26d733a7-6304-57da-b93e-295ccbe80bf8
-- title:
--   P2 M Ground Theory Heights  Theta Quadratic Field Arithmetic exists im ne zero 242f8dc2ab26: P2 M Ground Theory Heights  Theta Quadratic Field Arithmetic exists im ne zero 242f8dc2ab26
-- statement:
--   The P2 M Ground Theory Heights  Theta Quadratic Field Arithmetic exists im ne zero 242f8dc2ab26 construction uses the P2 M Ground Theory Heights  Theta Quadratic Field Arithmetic exists im ne zero 242f8dc2ab26 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/MirabolicInduction/EqOneOrNegOneOfMemTorsion.lean#L399-L401
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/MirabolicInduction/EqOneOrNegOneOfMemTorsion.lean#L399-L401

import Mathlib
import Definitions.hex_90.hex_b4.Def_GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticConductor
import Definitions.hex_04.hex_ba.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_MirabolicInduction_CfunOmStatements
import Definitions.hex_b4.hex_6c.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_MirabolicInduction_EqOneOrNegOneOfMemTorsion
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open GroundTheory.Heights₂.Theta.QuadraticFieldArithmetic
open NumberField Module Polynomial
variable {K : Type} [Field K] {d : ℕ} {x : K}

theorem P2M_GroundTheory_Heights__Theta_QuadraticFieldArithmetic_exists_im_ne_zero_242f8dc2ab26 (hd : 0 < d) (hx : x ^ 2 = -(d : K)) (σ : K →+* ℂ) :
    ∃ y : K, (σ y).im ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Theta».«QuadraticFieldArithmetic».«exists_im_ne_zero» := P2M_GroundTheory_Heights__Theta_QuadraticFieldArithmetic_exists_im_ne_zero_242f8dc2ab26
