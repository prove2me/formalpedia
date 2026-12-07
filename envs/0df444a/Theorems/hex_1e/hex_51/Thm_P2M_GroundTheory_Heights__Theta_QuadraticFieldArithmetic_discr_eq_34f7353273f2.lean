-- Prove2me | Theorems.hex_1e.hex_51.Thm_P2M_GroundTheory_Heights__Theta_QuadraticFieldArithmetic_discr_eq_34f7353273f2
-- name    : P2M_GroundTheory_Heights__Theta_QuadraticFieldArithmetic_discr_eq_34f7353273f2
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:36:14.647153+00:00
-- url     : https://prove2.me/theorems/1e51cbc1-6f08-516d-a09c-a1b88aefe884
-- title:
--   P2 M Ground Theory Heights  Theta Quadratic Field Arithmetic discr eq 34f7353273f2: P2 M Ground Theory Heights  Theta Quadratic Field Arithmetic discr eq 34f7353273f2
-- statement:
--   The P2 M Ground Theory Heights  Theta Quadratic Field Arithmetic discr eq 34f7353273f2 construction uses the P2 M Ground Theory Heights  Theta Quadratic Field Arithmetic discr eq 34f7353273f2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/MirabolicInduction/EqOneOrNegOneOfMemTorsion.lean#L273-L297
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/MirabolicInduction/EqOneOrNegOneOfMemTorsion.lean#L273-L297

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
variable {K : Type} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K] {d : ℕ} {x : K}

theorem P2M_GroundTheory_Heights__Theta_QuadraticFieldArithmetic_discr_eq_34f7353273f2 (hdp : d.Prime) (hd4 : d % 4 = 3) (hx : x ^ 2 = -(d : K)) :
    discr K = -(d : ℤ) := by sorry

alias «GroundTheory».«Heights₂».«Theta».«QuadraticFieldArithmetic».«discr_eq» := P2M_GroundTheory_Heights__Theta_QuadraticFieldArithmetic_discr_eq_34f7353273f2
