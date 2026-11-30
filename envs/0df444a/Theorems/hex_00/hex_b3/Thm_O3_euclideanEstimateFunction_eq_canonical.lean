-- Prove2me | Theorems.hex_00.hex_b3.Thm_O3_euclideanEstimateFunction_eq_canonical
-- name    : O3.euclideanEstimateFunction_eq_canonical
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:27:07.112958+00:00
-- url     : https://prove2.me/theorems/00b3fd46-3276-440c-97f3-0217c5b925dd
-- title:
--   O3: euclidean Estimate Function eq canonical
-- statement:
--   Exact canonical form of the literal recursive `Psi_k`.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage8EuclideanPhase.lean#L116-L134
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/O3/Stage8EuclideanPhase.lean#L116-L134

import Definitions.hex_6a.hex_70.Def_O3_Stage8EuclideanWeights
import Definitions.hex_85.hex_a1.Def_O3_Stage8EuclideanMinimizer
import Definitions.hex_7c.hex_73.Def_O3_Stage3Anchor
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Definitions.hex_49.hex_c2.Def_O3_Stage2RouteD
import Definitions.hex_99.hex_80.Def_O3_Stage8EuclideanPhase
set_option autoImplicit true
open O3

theorem O3.euclideanEstimateFunction_eq_canonical {d : ℕ}
    (P : AdmissibleInstance d 2) (M : ℝ) : ∀ k x,
    euclideanEstimateFunction P M k x =
      Stage8EuclideanMinimizer.euclideanPsi M P.x0
        (euclideanEstimateState P M k).cumulativeGradient
        (euclideanEstimateConstant P M k) x := by sorry
