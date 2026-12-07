-- Prove2me | Theorems.hex_17.hex_ea.Thm_P2M_GroundTheory_Heights__Theta_QuadraticFieldArithmetic_legendreSym_neg_eq_dc46db4a6c29
-- name    : P2M_GroundTheory_Heights__Theta_QuadraticFieldArithmetic_legendreSym_neg_eq_dc46db4a6c29
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:36:19.350757+00:00
-- url     : https://prove2.me/theorems/17ea92db-8dc9-515d-b28a-778a9fcf0f9b
-- title:
--   P2 M Ground Theory Heights  Theta Quadratic Field Arithmetic legendre Sym neg eq dc46db4a6c29: P2 M Ground Theory Heights  Theta Quadratic Field Arithmetic legendre Sym neg eq dc46db4a6c29
-- statement:
--   The P2 M Ground Theory Heights  Theta Quadratic Field Arithmetic legendre Sym neg eq dc46db4a6c29 construction uses the P2 M Ground Theory Heights  Theta Quadratic Field Arithmetic legendre Sym neg eq dc46db4a6c29 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/MirabolicInduction/EqOneOrNegOneOfMemTorsion.lean#L407-L422
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/MirabolicInduction/EqOneOrNegOneOfMemTorsion.lean#L407-L422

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

theorem P2M_GroundTheory_Heights__Theta_QuadraticFieldArithmetic_legendreSym_neg_eq_dc46db4a6c29 {p d : ℕ} [Fact p.Prime] [Fact d.Prime] (hp2 : p ≠ 2) (hd4 : d % 4 = 3) :
    legendreSym p (-(d : ℤ)) = legendreSym d p := by sorry

alias «GroundTheory».«Heights₂».«Theta».«QuadraticFieldArithmetic».«legendreSym_neg_eq» := P2M_GroundTheory_Heights__Theta_QuadraticFieldArithmetic_legendreSym_neg_eq_dc46db4a6c29
